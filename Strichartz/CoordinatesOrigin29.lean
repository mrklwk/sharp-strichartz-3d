module

public import Strichartz.BasisFrame
import all Strichartz.BasisFrame

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Explicit centered width-one coordinates, with no existence premise. -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Gauss.Signed.Coordinates
open ProductL2 Line.Fock

def standardPlane : PlaneH :=
  Cube.separatedInput (unitPacket (a:=(1:ℂ)) (by norm_num) 0)
    (unitPacket (a:=(1:ℂ)) (by norm_num) 0)

theorem standardPlane_width : Width (1:ℂ) standardPlane := by
  let ha : 0<(1:ℂ).re := by norm_num
  let q := unitPacket ha 0
  let C : ℂ := (↑‖Line.Fock.packet ha 0‖:ℂ)⁻¹
  have hu : ∀ᵐ t : ℝ ∂volume, q t=C*Complex.exp (-(t:ℂ)^2/2) := by
    filter_upwards [Lp.coeFn_smul C (Line.Fock.packet ha 0),packet_ae ha 0] with t ht he
    change (C • Line.Fock.packet ha 0) t=_
    rw [ht,Pi.smul_apply,smul_eq_mul,he,Line.Fock.kernel]
    simp only [zero_mul,one_mul,neg_mul,add_zero]
  have hp : ∀ᵐ x : Plane₂ ∂volume,
      q x.ofLp.1=C*Complex.exp (-(x.ofLp.1:ℂ)^2/2) ∧
      q x.ofLp.2=C*Complex.exp (-(x.ofLp.2:ℂ)^2/2) := by
    have hs : ∀ᵐ z : ℝ × ℝ ∂pairs,
        q z.1=C*Complex.exp (-(z.1:ℂ)^2/2) ∧ q z.2=C*Complex.exp (-(z.2:ℂ)^2/2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
        Measure.quasiMeasurePreserving_snd.ae hu] with z hx hy
      exact ⟨hx,hy⟩
    exact Cube.split_preserving.quasiMeasurePreserving.ae hs
  have hC : C≠0 := by
    apply inv_ne_zero
    exact_mod_cast packet_ne ha 0
  refine ⟨?_,ha,C^2,0,pow_ne_zero 2 hC,?_⟩
  · simp only [standardPlane,Cube.factor_norm,(unit_width ha 0).1,one_mul]
  · filter_upwards [Cube.factor_ae q q,hp] with x hx hy
    change Cube.separatedInput q q x=C^2*Complex.exp (-(1:ℂ)*(↑‖x‖:ℂ)^2/2+0)
    have hs : (↑‖x‖:ℂ)^2=(↑x.ofLp.1:ℂ)^2+(↑x.ofLp.2:ℂ)^2 := by
      have h := WithLp.prod_norm_sq_eq_of_L2 x
      simp only [Real.norm_eq_abs,sq_abs] at h
      exact_mod_cast h
    calc
      _ = q x.ofLp.1 * q x.ofLp.2 := hx
      _ = (C*Complex.exp (-(x.ofLp.1:ℂ)^2/2)) *
          (C*Complex.exp (-(x.ofLp.2:ℂ)^2/2)) := congrArg₂ (· * ·) hy.1 hy.2
      _ = _ := by
        rw [mul_mul_mul_comm,←Complex.exp_add,hs]
        apply congrArg₂ (· * ·)
        · exact (sq C).symm
        · apply congrArg Complex.exp
          ring

def origin : Coordinates standardPlane_width where
  c := 0
  d := 0
  phase := 1
  norm := norm_one
  ground := by simp only [one_smul]; rfl

@[simp] theorem origin_c : origin.c=0 := rfl
@[simp] theorem origin_d : origin.d=0 := rfl
@[simp] theorem origin_phase : origin.phase=1 := rfl

end Strichartz.Free.Gauss.Signed.Coordinates
