module

public import Strichartz.LeaderRow
import all Strichartz.LeaderRow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Controlling the two leading projections by a single Cauchy inequality -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Row
open ProductL2

theorem weight_top {p q : K} {u v : E} {a : ℝ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪q,p⟫_ℂ = 0)
    (h₁ : ∀ y, ⟪q,tensor u y⟫_ℂ = a*⟪v,y⟫_ℂ)
    (h₂ : ∀ x, ⟪q,tensor x v⟫_ℂ = a*⟪u,x⟫_ℂ)
    {b : ℝ} (hb : b ≤ a^2) :
    2*b + (a^2-b)*W p u v ≤ (a^2)^2+b^2+1/2 := by
  let c := ⟪tensor u v,p⟫_ℂ
  let x := tensor u (A p u)
  let y := tensor (B p v) v
  have hc : ‖c‖^2 ≤ 1 := by
    have h := norm_inner_le_norm (𝕜:=ℂ) (tensor u v) p
    rw [norm_tensor,hu,hv,hp,one_mul,one_mul] at h
    exact pow_le_one₀ (norm_nonneg _) h
  have hxy : ⟪x,y⟫_ℂ = ((‖c‖^2 : ℝ):ℂ) := by
    unfold x y c
    rw [inner_tensor,B_inner,inner_A,← inner_conj_symm p (tensor u v),
      Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hx : ⟪p,x⟫_ℂ = ((‖A p u‖^2 : ℝ):ℂ) := (inner_A _ _ _).symm.trans (sqE _)
  have hy : ⟪p,y⟫_ℂ = ((‖B p v‖^2 : ℝ):ℂ) := (inner_B _ _ _).symm.trans (sqE _)
  have hw : ‖p-(x+y)‖^2 = 1-W p u v+2*‖c‖^2 := by
    rw [norm_sub_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),inner_add_right,hx,hy,hxy,hp]
    unfold x y
    rw [norm_tensor,norm_tensor,hu,hv,one_mul,mul_one,← Complex.ofReal_add]
    change 1^2-2*(‖A p u‖^2+‖B p v‖^2)+(‖A p u‖^2+2*‖c‖^2+‖B p v‖^2) = _
    unfold W
    ring
  have he : ⟪q,p-(x+y)⟫_ℂ = -2*a*c := by
    unfold x y c
    rw [inner_sub_right,inner_add_right,h₁,h₂,A_inner,B_inner,ho]
    ring
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) q (p-(x+y))) 2
  rw [hq,one_mul,he,hw,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs] at hh
  norm_num at hh
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr hc) (add_nonneg (sq_nonneg (a^2-1/2)) (sq_nonneg (b-1/2))),
    mul_nonneg (sq_nonneg ‖c‖) (add_nonneg (sq_nonneg (a^2-1/2)) (sq_nonneg (b-2*a^2+1/2)))]

end Strichartz.Free.Row
