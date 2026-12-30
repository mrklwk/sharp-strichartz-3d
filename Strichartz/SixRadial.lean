module

public import Strichartz.SixRadialContract
import all Strichartz.SixRadialContract

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Continuous radial frame with an arbitrary planar factor

For each chirp and scale, Parseval in the plane expresses the squared
norm of the contraction as a sum of scalar radial frame coefficients.
Their integrals are summable by Parseval on the product space.
-/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace
namespace Strichartz.Free.Six.Radial
open ProductL2

variable (n : ℕ) (A B : ℝ) (F : Full)

theorem contraction_integral :
    (∫ q, ‖R n A B F q‖^2 / (4*π*q.1^2) ∂parameters) =
      factor n A B / ((n:ℝ)+1) * ‖F‖^2 := by
  let G (i : ℕ × ℕ) := field n A B (slice F (planeBasis i))
  have hi (i : ℕ × ℕ) : Integrable (G i) parameters := (frame n A B _).1
  have hs : HasSum (fun i => ∫ q, G i q ∂parameters)
      (factor n A B / ((n:ℝ)+1) * ‖F‖^2) :=
    ((slice_sum F).mul_left _).congr_fun fun i => (frame n A B _).2
  have hn : Summable (fun i => ∫ q, ‖G i q‖ ∂parameters) := by
    refine hs.summable.congr fun i => ?_
    apply integral_congr_ae
    exact .of_forall fun q => (Real.norm_of_nonneg (show 0 ≤ G i q by
      unfold G field
      positivity)).symm
  have he : (fun q => ‖R n A B F q‖^2 / (4*π*q.1^2)) =ᵐ[parameters] fun q => ∑' i, G i q := by
    filter_upwards [positive_ae] with q hq
    symm
    refine HasSum.tsum_eq (((basis_tight planeBasis (R n A B F q)).div_const _).congr_fun
      fun i => ?_)
    rw [norm_inner_symm,inner_R_coefficient n A B F hq]
    rfl
  rw [integral_congr_ae he]
  exact (hasSum_integral_of_summable_integral_norm hi hn).unique hs

private theorem zero_packet (a b : ℝ) : packet n 0 0 a b = 0 := by
  by_cases ha : 0 < a
  · apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [packet_norm n 0 0 b ha]
    simp [factor]
  · rw [packet,dif_neg ha]

private theorem zero_R (q : ℝ × ℝ) : R n 0 0 F q = 0 := by
  apply ext_inner_right ℂ
  intro u
  rw [R_inner,zero_packet,← tensorMap_apply,map_zero,inner_zero_right,inner_zero_left]

theorem contraction_frame :
    Integrable (fun q => ‖R n A B F q‖^2 / (4*π*q.1^2)) parameters ∧
      (∫ q, ‖R n A B F q‖^2 / (4*π*q.1^2) ∂parameters) =
        factor n A B / ((n:ℝ)+1) * ‖F‖^2 := by
  refine ⟨?_,contraction_integral n A B F⟩
  by_cases hf : F = 0
  · simp [hf,R]
  by_cases hz : A = 0 ∧ B = 0
  · simp [hz,zero_R]
  have hp : 0 < factor n A B := by
    unfold factor
    by_cases h : B = 0
    · have hn : A ≠ 0 := fun ha => hz ⟨ha,h⟩
      simp only [h,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
      positivity
    · positivity
  apply Integrable.of_integral_ne_zero
  rw [contraction_integral]
  have hF := norm_pos_iff.mpr hf
  positivity

theorem contraction_basic :
    Integrable (fun q => ‖R n 1 0 F q‖^2 / (4*π*q.1^2)) parameters ∧
      (∫ q, ‖R n 1 0 F q‖^2 / (4*π*q.1^2) ∂parameters) = ‖F‖^2 / ((n:ℝ)+1) := by
  refine ⟨(contraction_frame n 1 0 F).1,(contraction_integral n 1 0 F).trans ?_⟩
  simp [factor,div_eq_mul_inv,mul_comm]

theorem contraction_tangent :
    Integrable (fun q => ‖R n (n+2) (-1) F q‖^2 / (4*π*q.1^2)) parameters ∧
      (∫ q, ‖R n (n+2) (-1) F q‖^2 / (4*π*q.1^2) ∂parameters) =
        ((n:ℝ)+2) * (‖F‖^2 / ((n:ℝ)+1)) := by
  refine ⟨(contraction_frame n (n+2) (-1) F).1,(contraction_integral n (n+2) (-1) F).trans ?_⟩
  unfold factor
  ring

theorem contraction_combined :
    (∫ q, ((‖R n 1 0 F q‖^2 + ‖R n (n+2) (-1) F q‖^2) / ((n:ℝ)+3)) /
      (4*π*q.1^2) ∂parameters) = ‖F‖^2 / ((n:ℝ)+1) := by
  simp_rw [div_right_comm _ ((n:ℝ)+3) (4*π*(_ : ℝ)^2),add_div]
  rw [integral_add ((contraction_basic n F).1.div_const _)
    ((contraction_tangent n F).1.div_const _),integral_div,integral_div,
    (contraction_basic n F).2,(contraction_tangent n F).2]
  field_simp
  ring

end Strichartz.Free.Six.Radial
