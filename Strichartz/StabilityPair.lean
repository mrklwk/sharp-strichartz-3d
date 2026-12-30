module

public import Strichartz.StabilitySix
import all Strichartz.StabilitySix
public import Strichartz.SmoothPlane
import all Strichartz.SmoothPlane
public import Strichartz.PuritySwapTensor
import all Strichartz.PuritySwapTensor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The physical two-particle projection. No choice of Hermite basis or
phase convention is required to identify its deficit. -/
noncomputable section
open MeasureTheory Real Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Stability
open Gauss ProductL2

def Q : PairH →L[ℂ] PairH := (Collision.sub (gaussianPair Plane₂))ᗮ.starProjection
def D (g : PlaneH) := ‖Q (tensor g g)‖^2

theorem D_nonneg (g : PlaneH) : 0 ≤ D g := sq_nonneg _
theorem Q_bound (x : PairH) : ‖Q x‖ ≤ ‖x‖ := norm_starProjection_apply_le _ _

theorem deficit {g : PlaneH} (hg : ‖g‖ = 1) :
    D g = 1 - ‖pairProj (Collision.generators Plane₂) g g‖^2 := by
  rw [Smooth.pair_generators_eq]
  have h := norm_sq_eq_add_norm_sq_starProjection (tensor g g)
    (Collision.sub (gaussianPair Plane₂))
  rw [norm_tensor,hg,one_mul,one_pow] at h
  change 1 = ‖pairProj (gaussianSet Plane₂) g g‖^2 + D g at h
  linarith only [h]

theorem deficit_head {F : H} {ι : Type} (d : Decomposition F ι) :
    D (d.g (.inl ())) = 1 - d.headPlane := by
  rw [deficit (d.plane.norm_eq_one (.inl ()))]
  exact congrArg (fun r : ℝ => 1-r)
    (plane_projection (d.g (.inl ())) (d.g (.inl ()))).2.symm

theorem Q_gaussian {G : PlaneH} {a : ℂ} (hG : Width a G) :
    Q (tensor G G) = 0 := by
  obtain ⟨_,_,C,b,_,he⟩ := hG
  let F : Spacetime Plane₂ → ℂ := fun z =>
    C^2 * Complex.exp (a * (z.ofLp.2:ℂ) / (4 * (π:ℂ)) + b z.ofLp.1)
  have hm : Measurable F := by
    apply Continuous.measurable
    unfold F
    fun_prop
  apply starProjection_orthogonal_apply_eq_zero
  apply (gaussianPair_family Plane₂).total hm
  filter_upwards [tensor_ae G G,Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with z hz h₁ h₂
  rw [hz,h₁,h₂,mul_mul_mul_comm,← Complex.exp_add,← sq]
  unfold F pairMomentum momentum
  rw [WithLp.ofLp_add,WithLp.ofLp_toLp,WithLp.ofLp_toLp,Prod.fst_add,Prod.snd_add,map_add]
  congr 2
  push_cast
  field_simp
  ring

def overlap (g G : PlaneH) := ‖⟪g,G⟫_ℂ‖^2
def part (g G : PlaneH) := ⟪G,g⟫_ℂ • G
def mix (g G : PlaneH) := Q (tensor (part g G) g + tensor g (part g G))
def moment (g G : PlaneH) := (⟪Q (tensor g g),mix g G⟫_ℂ).re

theorem overlap_le {g G : PlaneH} (hg : ‖g‖ = 1) (hG : ‖G‖ = 1) :
    overlap g G ≤ 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) g G
  rw [hg,hG,one_mul] at h
  exact pow_le_one₀ (norm_nonneg _) h

theorem norm_part {g G : PlaneH} (hG : ‖G‖ = 1) :
    ‖part g G‖ = ‖⟪g,G⟫_ℂ‖ := by
  rw [part,norm_smul,hG,mul_one,norm_inner_symm]

theorem part_bound {g G : PlaneH} (hg : ‖g‖ = 1) (hG : ‖G‖ = 1) :
    ‖part g G‖ ≤ 1 := by
  rw [norm_part hG]
  simpa only [hg,hG,one_mul] using norm_inner_le_norm (𝕜 := ℂ) g G

theorem mix_bound {g G : PlaneH} (hg : ‖g‖ = 1) (hG : ‖G‖ = 1) :
    ‖mix g G‖ ≤ 2 := by
  refine (Q_bound _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_tensor,norm_tensor,hg]
  linarith only [part_bound hg hG]

end Strichartz.Free.Stability
