module

public import Strichartz.Split
import all Strichartz.Split

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Estimating the quadratic term by two orthogonal weights

Weights include any normalization needed for the choice of measure.
-/

noncomputable section
open MeasureTheory
namespace Strichartz.Schmidt

/-- The weighted arithmetic and geometric mean inequality in cubed form. -/
theorem quad_weight {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hz : Z^3 ≤ (112867/100000 : ℝ)^3 * X^2 * Y) :
    Z ≤ 112867/300000 * (2*X+Y) := by
  have h := mul_nonneg (sq_nonneg (X-Y)) (show 0 ≤ 8*X+Y by positivity)
  have hc : Z^3 ≤ (112867/300000 * (2*X+Y))^3 := by linarith only [h,hz]
  by_contra! hn
  have hr : 0 ≤ 112867/300000 * (2*X+Y) := by positivity
  exact (not_lt_of_ge hc) (pow_lt_pow_left₀ hn hr (by decide))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f v r : Ω → ℂ} {K c t x D : ℝ}

/-- Weighted diagonal estimates together with cancellation of the mixed term. -/
structure OrthogonalWeight (μ : Measure Ω) (v r : Ω → ℂ) (X : Ω → ℝ) (a b : ℝ) : Prop where
  iv : Integrable (fun s => X s*‖v s‖^2) μ
  ir : Integrable (fun s => X s*‖r s‖^2) μ
  imix : Integrable (fun s => X s*(star (v s) * r s).re) μ
  hv : (∫ s, X s*‖v s‖^2 ∂μ) ≤ a
  hr : (∫ s, X s*‖r s‖^2 ∂μ) ≤ b
  orth : (∫ s, X s*(star (v s)*r s).re ∂μ) = 0

theorem OrthogonalWeight.bound {X : Ω → ℝ} {a b : ℝ}
    (h : OrthogonalWeight μ v r X a b) (l t : ℝ) :
    Integrable (fun s => X s * ‖l • v s + t • r s‖^2) μ ∧
    (∫ s, X s*‖l • v s + t • r s‖^2 ∂μ) ≤ l^2 * a + t^2 * b := by
  have he : (fun s => X s * ‖l • v s + t • r s‖^2) = fun s =>
      l^2*(X s*‖v s‖^2) + (2*l*t)*(X s*(star (v s)*r s).re) + t^2*(X s*‖r s‖^2) := by
    funext s
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [he]
  have h₁ := h.iv.const_mul (l^2)
  have h₂ := h.imix.const_mul (2*l*t)
  have h₃ := h.ir.const_mul (t^2)
  have h₁₂ := h₁.add h₂
  change Integrable (fun s => l^2*(X s*‖v s‖^2) + (2*l*t)*(X s*(star (v s)*r s).re)) μ at h₁₂
  refine ⟨h₁₂.add h₃, ?_⟩
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]
  simp only [integral_const_mul, h.orth, mul_zero, add_zero]
  exact add_le_add (mul_le_mul_of_nonneg_left h.hv (sq_nonneg l))
    (mul_le_mul_of_nonneg_left h.hr (sq_nonneg t))

private theorem distribute {z X Y : ℝ} (h : z ≤ 112867/300000*(2*X+Y)) (a : ℝ) :
    z*a^2 ≤ 112867/300000*(2*(X*a^2)+Y*a^2) := by
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a)]

theorem ProductVariation.quad_le {X Y : Ω → ℝ} (p : ProductVariation μ f v r K c t)
    (hX : OrthogonalWeight μ v r X (1-D) x) (hY : OrthogonalWeight μ v r Y 1 (1/3))
    (h : ∀ᵐ s ∂μ, ‖v s‖ ^ (4/3 : ℝ) ≤ 112867/300000 * (2*X s + Y s)) :
    quad μ v r t ≤ 112867/300000 * (2*(U t*(1-D) + t^2*x) + U t + t^2/3) := by
  have hi := mixed_integrable (w := fun s => (j t*R t) • v s + t • r s)
    p.hv (p.finite _ _)
  obtain ⟨ix,hx⟩ := hX.bound (j t*R t) t
  obtain ⟨iy,hy⟩ := hY.bound (j t*R t) t
  have hb := (((ix.const_mul 2).add iy).const_mul (112867/300000 : ℝ))
  simp only [Pi.add_apply] at hb
  have hle := integral_mono_ae hi hb (h.mono (fun s hs =>
    distribute hs ‖(j t*R t) • v s + t • r s‖))
  unfold quad
  apply hle.trans
  rw [integral_const_mul, integral_add (ix.const_mul 2) iy, integral_const_mul]
  unfold U
  linarith only [hx,hy]

end Strichartz.Schmidt
