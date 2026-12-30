module

public import Strichartz.SharpExtractWidth
import all Strichartz.SharpExtractWidth

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Moving the line test to the planar Gaussian's width -/
noncomputable section
open Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem complement_sq {x u : E} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    ‖x - ⟪u,x⟫_ℂ • u‖^2 = 1 - ‖⟪u,x⟫_ℂ‖^2 := by
  have h : ⟪u,x - ⟪u,x⟫_ℂ • u⟫_ℂ = 0 := by
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hu]
    norm_num
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (⟪u,x⟫_ℂ • u)
    (x-⟪u,x⟫_ℂ • u) (by rw [inner_smul_left,h,mul_zero])
  rw [add_sub_cancel,norm_smul,hu,mul_one,hx] at he
  linarith only [he]

theorem hit_move {x q u : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) :
    ‖⟪x,u⟫_ℂ‖ * ‖⟪u,q⟫_ℂ‖ ≤ ‖⟪x,q⟫_ℂ‖ +
      √((1-‖⟪x,u⟫_ℂ‖^2)*(1-‖⟪u,q⟫_ℂ‖^2)) := by
  rw [norm_inner_symm x u,← complement_sq hx hu,← complement_sq hq hu,
    ← mul_pow,Real.sqrt_sq (by positivity)]
  have he := norm_inner_le_norm (𝕜 := ℂ) (x - ⟪u,x⟫_ℂ • u) (q - ⟪u,q⟫_ℂ • u)
  have h : ⟪u,q - ⟪u,q⟫_ℂ • u⟫_ℂ = 0 := by
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hu]
    norm_num
  rw [inner_sub_left,inner_smul_left,h,mul_zero,sub_zero,inner_sub_right,inner_smul_right] at he
  have hn := norm_sub_le ⟪x,q⟫_ℂ (⟪x,q⟫_ℂ-⟪u,q⟫_ℂ*⟪x,u⟫_ℂ)
  rw [sub_sub_cancel,norm_mul,mul_comm,norm_inner_symm x u] at hn
  exact hn.trans (add_le_add le_rfl he)

theorem line_moved {x q u : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) (hu : ‖u‖ = 1)
    (hxu : 844/1000 ≤ ‖⟪x,u⟫_ℂ‖^2) (huq : 98/100 ≤ ‖⟪u,q⟫_ℂ‖^2) :
    85/100 ≤ ‖⟪x,q⟫_ℂ‖ := by
  have h₁ : 918/1000 ≤ ‖⟪x,u⟫_ℂ‖ :=
    (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp ((by norm_num : (918/1000:ℝ)^2 ≤ 844/1000).trans hxu)
  have h₂ : 989/1000 ≤ ‖⟪u,q⟫_ℂ‖ :=
    (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp ((by norm_num : (989/1000:ℝ)^2 ≤ 98/100).trans huq)
  have h₃ : ‖⟪u,q⟫_ℂ‖ ≤ 1 := by
    simpa only [hu,hq,one_mul] using norm_inner_le_norm (𝕜 := ℂ) u q
  have h₄ : 0 ≤ 1 - ‖⟪u,q⟫_ℂ‖^2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) h₃)
  have hs : √((1-‖⟪x,u⟫_ℂ‖^2)*(1-‖⟪u,q⟫_ℂ‖^2)) ≤ 56/1000 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    exact (mul_le_mul (by linarith : 1-‖⟪x,u⟫_ℂ‖^2 ≤ 156/1000)
      (by linarith : 1-‖⟪u,q⟫_ℂ‖^2 ≤ 2/100) h₄ (by norm_num)).trans (by norm_num)
  linarith only [hit_move hx hq hu,hs,mul_le_mul h₁ h₂ (by norm_num) (norm_nonneg _)]

end Strichartz.Free.Gauss
