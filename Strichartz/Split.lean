module

public import Strichartz.Signed
import all Strichartz.Signed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Splitting the weighted square

Here v denotes the whole leading product (called h in the manuscript).
The parameter c is the reciprocal of the leading Schmidt coefficient.
-/

noncomputable section
open MeasureTheory
namespace Strichartz.Schmidt

private theorem split_sq (v r : ℂ) (t l k : ℝ) :
    ‖l • v + t • r‖^2 = ((1-k^2)*l^2)*‖v‖^2 +
      (2*t*l*(1-k))*(star v * r).re + ‖(k*l) • v + t • r‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

theorem split_point (f v r : ℂ) {t c : ℝ} (hc : c^2 = w t)
    (he : c • f = v + t • r) :
    ‖v‖^(4/3 : ℝ)*‖c • f-(3/20*c^2) • v‖^2 +
        (81/2000*(w t)^2)*‖v‖^(10/3 : ℝ) =
    Q t*‖v‖^(10/3 : ℝ) +
    A t*(17/10*‖v‖^(10/3 : ℝ) + ‖v‖^(4/3 : ℝ)*(star v * r).re) +
    ‖v‖^(4/3 : ℝ)*‖(j t*R t) • v + t • r‖^2 := by
  have hm : ‖v‖ ^ (10/3 : ℝ) = ‖v‖ ^ (4/3 : ℝ) * ‖v‖^2 := by
    rw [← Real.rpow_add_natCast' (norm_nonneg v) (by norm_num : (4/3 : ℝ) + ↑(2 : ℕ) ≠ 0)]
    norm_num
  have hv : c • f-(3/20*c^2) • v = R t • v + t • r := by
    rw [he, hc]
    simp only [R, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hv, split_sq v r t (R t) (j t), hm]
  unfold Q A
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f v r : Ω → ℂ} {K c t x D : ℝ}

def cross (μ : Measure Ω) (v r : Ω → ℂ) :=
  ∫ s, ‖v s‖^(4/3 : ℝ)*(star (v s) * r s).re ∂μ

def quad (μ : Measure Ω) (v r : Ω → ℂ) (t : ℝ) :=
  ∫ s, ‖v s‖^(4/3 : ℝ)*‖(j t*R t) • v s + t • r s‖^2 ∂μ

/-- Hypotheses prior to estimating the centered and quadratic terms. -/
structure ProductVariation (μ : Measure Ω) (f v r : Ω → ℂ) (K c t : ℝ) : Prop
    extends Variation μ f v K c where
  scale : c^2 = w t
  c_nonneg : 0 ≤ c
  decomp : ∀ᵐ s ∂μ, c • f s = v s + t • r s
  finite : ∀ a b : ℝ, Integrable (fun s => ‖a • v s + b • r s‖^(10/3 : ℝ)) μ
  ge_one : 1 ≤ K
  product_le : mass μ v ≤ K

theorem ProductVariation.split (p : ProductVariation μ f v r K c t) :
    square μ f v c (3/20) + (81/2000*(w t)^2)*mass μ v =
    Q t*mass μ v + A t*(17/10*mass μ v + cross μ v r) + quad μ v r t := by
  have h₁ := mixed_scaled_integrable (a := 3/20) (f := f) (c := c) p.hv p.hp
  have h₂ := p.hv.const_mul (81/2000*(w t)^2)
  have h₃ := p.hv.const_mul (Q t)
  have h₄ := p.hv.const_mul (17/10)
  have h₅ := euler_integrable (μ := μ) (f := v) (g := r)
    (fun b => by simpa only [Complex.real_smul, Complex.ofReal_one, one_mul] using p.finite 1 b)
  have h₆ := mixed_integrable (w := fun s => (j t*R t) • v s + t • r s)
    p.hv (p.finite _ _)
  have h₇ := (h₄.add h₅).const_mul (A t)
  have hi := integral_congr_ae (μ := μ) (p.decomp.mono
    (fun s hs => split_point (f s) (v s) (r s) p.scale hs))
  simp only [Pi.add_apply] at h₇
  have h₈ := h₃.add h₇
  change Integrable (fun s => Q t*‖v s‖^(10/3 : ℝ) +
    A t*(17/10*‖v s‖^(10/3 : ℝ) + ‖v s‖^(4/3 : ℝ)*(star (v s) * r s).re)) μ at h₈
  rw [integral_add h₁ h₂, integral_add h₈ h₆, integral_add h₃ h₇] at hi
  simp only [integral_const_mul, integral_add h₄ h₅] at hi
  exact hi

end Strichartz.Schmidt
