module

public import Strichartz.LineFockReduction
import all Strichartz.LineFockReduction

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Compactness of positive superlevels by a uniform local estimate
for translated entire functions. -/
noncomputable section
open MeasureTheory Real Filter Metric
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model

variable {A : ℂ → ℂ} (ha : Differentiable ℂ A) (hb : ∀ z, overlap A z ≤ 1)

theorem local_exp {w : ℂ} (hw : ‖w‖ ≤ 1/2) : exp (‖w‖^2) ≤ 2 := by
  have hi : ‖w‖^2 ≤ 1/4 := by nlinarith [norm_nonneg w]
  refine (exp_le_exp.mpr hi).trans ?_
  exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

include ha hb in
theorem local_bound (z : ℂ) {w : ℂ} (hw : ‖w‖ ≤ 1/4) :
    ‖Projection.Model.center A z 0 - Projection.Model.center A z w‖ ≤ 8 * ‖w‖ := by
  have hd : Differentiable ℂ (Projection.Model.center A z) := by unfold Projection.Model.center; fun_prop
  have he (x : ℂ) (hx : x ∈ closedBall (0:ℂ) (1/4)) :
      ‖deriv (Projection.Model.center A z) x‖ ≤ 8 := by
    have hc (y : ℂ) (hy : y ∈ sphere x (1/4)) : ‖Projection.Model.center A z y‖ ≤ 2 := by
      have hn : ‖y‖ ≤ 1/2 := by
        rw [mem_closedBall_zero_iff] at hx
        have hf := norm_le_norm_sub_add y x
        rw [mem_sphere_iff_norm.mp hy] at hf
        linarith
      have h' : ‖Projection.Model.center A z y‖^2 ≤ 2 := by
        rw [center_norm]
        exact (mul_le_of_le_one_right (exp_pos _).le (hb _)).trans (local_exp hn)
      nlinarith only [h']
    exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0:ℝ) < 1/4) hd.diffContOnCl hc).trans (by norm_num)
  have h := (convex_closedBall (0:ℂ) (1/4)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hd x) he (mem_closedBall_zero_iff.mpr hw)
    (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1/4))
  simpa using h

include ha hb in
theorem neighborhood {x : ℝ} (hx : 0 < x) {z y : ℂ} (hz : x ≤ overlap A z)
    (hy : y ∈ ball z (√x/16)) : x/8 ≤ overlap A y := by
  have hs : √x ≤ 1 := sqrt_le_one.mpr (hz.trans (hb _))
  rw [mem_ball,dist_eq_norm] at hy
  have hw : ‖y-z‖ ≤ 1/4 := by linarith
  have h₁ := local_bound ha hb z hw
  have h₂ := norm_le_norm_sub_add (Projection.Model.center A z 0) (Projection.Model.center A z (y-z))
  have h₃ : √x ≤ ‖Projection.Model.center A z 0‖ := by
    rw [sqrt_le_iff]
    refine ⟨norm_nonneg _,?_⟩
    simpa only [center_norm,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      exp_zero,one_mul,zero_add] using hz
  have h₄ : √x/2 ≤ ‖Projection.Model.center A z (y-z)‖ := by linarith only [h₁,h₂,h₃,hy]
  have h₅ := pow_le_pow_left₀ (by positivity) h₄ 2
  rw [div_pow,sq_sqrt hx.le,center_norm,sub_add_cancel] at h₅
  have h₆ := mul_le_mul_of_nonneg_right (local_exp (show ‖y-z‖ ≤ 1/2 by linarith))
    (overlap_pos A y)
  linarith only [h₅,h₆]

include ha hb in
theorem compact_levels (hi : Integrable (overlap A) volume) {x : ℝ} (hx : 0 < x) :
    IsCompact {z | x ≤ overlap A z} := by
  have hc : Continuous (overlap A) := by unfold overlap; have h := ha.continuous; fun_prop
  have h₁ := isClosed_le (continuous_const (y:=x/8)) hc
  have hr : 0 < √x/16 := by positivity
  obtain ⟨K,_,hk,he⟩ := h₁.measurableSet.exists_isCompact_diff_lt
    (hi.measure_ge_lt_top (by positivity)).ne (measure_ball_pos volume (0:ℂ) hr).ne'
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall 0
  apply (isCompact_closedBall (0:ℂ) (R+√x/16)).of_isClosed_subset
    (isClosed_le continuous_const hc)
  intro z hz
  rw [mem_closedBall]
  by_contra! hn
  apply he.not_ge
  rw [← Measure.addHaar_ball_center volume z]
  apply measure_mono
  intro y hy
  refine ⟨neighborhood ha hb hx hz hy,fun h => ?_⟩
  have h' := mem_closedBall.mp (hR h)
  have hd := dist_triangle z y 0
  rw [dist_comm z y] at hd
  linarith only [hd,h',hn,mem_ball.mp hy]

end Strichartz.Free.Gauss.Line.Fock
