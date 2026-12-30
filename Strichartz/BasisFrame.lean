module

public import Strichartz.BasisShiftLow
import all Strichartz.BasisShiftLow
public import Strichartz.BasisAngularLow
import all Strichartz.BasisAngularLow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual signed oscillator frame for every plane Gaussian. Its modes
are independent of the line factor and of the input to be projected. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Signed
open Projection.Schur ProductL2 Line.Fock

structure Coordinates {a : ℂ} {p : PlaneH} (hp : Width a p) where
  c : ℂ
  d : ℂ
  phase : ℂ
  norm : ‖phase‖ = 1
  ground : p = phase • Cube.separatedInput (unitPacket hp.2.1 c) (unitPacket hp.2.1 d)

namespace Coordinates
variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem exists_coordinates (hp : Width a p) : Nonempty (Coordinates hp) := by
  obtain ⟨c,d,C,hC,h⟩ := width_packets hp
  exact ⟨⟨c,d,C,hC,h⟩⟩

def standard (hp : Width a p) : Coordinates hp := Classical.choice (exists_coordinates hp)

def basis (w : Coordinates hp) :=
  cartesian w.phase (Basis.shifted hp.2.1 w.c) (Basis.shifted hp.2.1 w.d)

def modes (w : Coordinates hp) := Angular.mode w.basis

theorem ground_eq : w.basis (0,0) = p := by
  simp only [basis,cartesian,Basis.shifted_zero]
  exact w.ground.symm

theorem tight : Tight w.modes :=
  Angular.tight _ (cartesian_tight w.norm (basis_tight _) (basis_tight _))

theorem head : w.modes (0,0,0) = p := (Angular.head w.basis).trans w.ground_eq

theorem orthogonal {d : Mode} (hd : twice d.1 d.2.1 = 2) : ⟪p,w.modes d⟫_ℂ = 0 := by
  have hn : (0,0,0) ≠ d := by
    rintro rfl
    exact (by decide : twice 0 0 ≠ 2) hd
  have hs := w.tight p
  have hu := hs.summable.sum_le_tsum {(0,0,0),d} (fun i _ => sq_nonneg _)
  rw [hs.tsum_eq,Finset.sum_pair hn,w.head,inner_self_eq_norm_sq_to_K,hp.1] at hu
  simp only [RCLike.ofReal_one,one_pow,norm_one] at hu
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (⟪p,w.modes d⟫_ℂ)]

theorem tangent (d : Mode) (hd : twice d.1 d.2.1 = 2) : TangentForm p (w.modes d) := by
  have h := Angular.low w.basis
    (cartesian_low w.phase (Basis.shifted_low hp.2.1 w.c) (Basis.shifted_low hp.2.1 w.d)) d hd
  rw [w.ground_eq] at h
  exact h

def frame (v : LineH) : Frame p v :=
  Frame.ofTangentForm hp v w.modes w.head (Angular.vacant w.basis 0) (project_tight w.tight)
    (fun i hi => ⟨w.orthogonal hi,w.tangent i hi⟩)

theorem stationary {F : H} {v : LineH} {c : ℝ} (hc : PlaneComponent F a p v c)
    (hb : BestPlane F p v) (d : Mode) (hd : twice d.1 d.2.1 = 2) :
    ⟪project (w.modes d) (input F p v c),v⟫_ℂ = 0 := by
  obtain ⟨ho,hv,hi⟩ := (w.frame v).tangent d hd
  exact project_tangent hc hb ho hv hi

end Coordinates
end Strichartz.Free.Gauss.Signed
