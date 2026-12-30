module

public import Strichartz.StabilitySix
import all Strichartz.StabilitySix

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A polynomial estimate for the high degree k=2 part of (24). Only
the second and fourth moments of the centered slot difference are needed.
This avoids an integral with complex parameters. -/
noncomputable section
open Real MeasureTheory Set
namespace Strichartz.Free.Stability

/-- The Bernoulli entropy estimate follows by differentiating in the second
argument. This only needs one derivative. -/
theorem entropy {q d : ℝ} (hq : 0 < q) (hq1 : q < 1) (hd : 0 < d) (hd1 : d < 1) :
    2*(d-q)^2 ≤ q*(log q-log d) + (1-q)*(log (1-q)-log (1-d)) := by
  let F := fun x => q*(log q-log x) + (1-q)*(log (1-q)-log (1-x)) - 2*(x-q)^2
  let R := fun x : ℝ => (1-2*x)^2/(x*(1-x))
  have derivF (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt F ((x-q)*R x) x := by
    have hx' := sub_pos.mpr hx.2
    have h1 := ((Real.hasDerivAt_log hx.1.ne').const_sub (log q)).const_mul q
    have h2 := ((((hasDerivAt_id' x).const_sub 1).log hx'.ne').const_sub
      (log (1-q))).const_mul (1-q)
    have h3 := (((hasDerivAt_id' x).sub_const q).pow 2).const_mul 2
    convert (h1.add h2).sub h3 using 1
    unfold R
    have hx0 := hx.1
    field_simp
    ring
  have hpos (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 ≤ R x :=
    div_nonneg (sq_nonneg _) (mul_pos hx.1 (sub_pos.mpr hx.2)).le
  have hdiff : DifferentiableOn ℝ F (Ioo 0 1) :=
    fun x hx => (derivF x hx).differentiableAt.differentiableWithinAt
  suffices h : F q ≤ F d by
    simpa [F,sub_nonneg] using h
  rcases le_total q d with h | h
  · have hi : Icc q d ⊆ Ioo (0:ℝ) 1 :=
      fun _ hx => ⟨hq.trans_le hx.1,hx.2.trans_lt hd1⟩
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc q d) (hdiff.mono hi).continuousOn
      (hdiff.mono (interior_subset.trans hi)) (fun x hx => by
        have hh := interior_subset hx
        rw [(derivF x (hi hh)).deriv]
        exact mul_nonneg (sub_nonneg.mpr hh.1) (hpos x (hi hh)))
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · have hi : Icc d q ⊆ Ioo (0:ℝ) 1 :=
      fun _ hx => ⟨hd.trans_le hx.1,hx.2.trans_lt hq1⟩
    have hm := antitoneOn_of_deriv_nonpos (convex_Icc d q) (hdiff.mono hi).continuousOn
      (hdiff.mono (interior_subset.trans hi)) (fun x hx => by
        have hh := interior_subset hx
        rw [(derivF x (hi hh)).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh.2) (hpos x (hi hh)))
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

/-- Quartic majorant in the displacement. -/
theorem exp_quartic {N x : ℝ} (hN : 10 ≤ N) :
    exp (-N*x^2) ≤ 1-21/4*x^2+8*x^4 := by
  have hb : 0 ≤ 1-21/4*x^2+8*x^4 := by linarith only [sq_nonneg (64*x^2-21)]
  have hp : 0 ≤ 115/2*(x^2)^2 - 61/2*x^2 + 19/4 := by
    linarith only [sq_nonneg (230*x^2-61)]
  have hs : 0 ≤ 400*x^2*(x^2-3/10)^2 := by positivity
  have h := mul_le_mul_of_nonneg_right
    (Real.quadratic_le_exp_of_nonneg (show 0 ≤ 10*x^2 by positivity)) hb
  have he : exp (-N*x^2) ≤ exp (-(10*x^2)) := exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right hN (sq_nonneg x)])
  refine he.trans ?_
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [h,mul_nonneg (sq_nonneg x) (add_nonneg hs hp)]

theorem circle_moment {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ} {A B N : ℝ} (hN : 10 ≤ N) (hB : B^2 = 3/16-A^2/3)
    (h2 : (∫ x, X x ^ 2 ∂μ) = A^2+B^2/2)
    (h4 : (∫ x, X x ^ 4 ∂μ) = A^4+3*A^2*B^2+3*B^4/8)
    (i2 : Integrable (fun x => X x ^ 2) μ)
    (i4 : Integrable (fun x => X x ^ 4) μ)
    {Z : α → ℝ} (hi : Integrable Z μ) (hZ : ∀ᵐ x ∂μ, Z x ≤ exp (-N*X x^2)) :
    (∫ x, Z x ∂μ) ≤ 157/256 := by
  have h := integral_mono_ae hi
    (((integrable_const (1:ℝ)).sub (i2.const_mul (21/4))).add (i4.const_mul 8))
    (by filter_upwards [hZ] with x hx; exact hx.trans (exp_quartic hN))
  simp only [Pi.add_apply] at h
  rw [integral_add ((integrable_const (1:ℝ)).sub (i2.const_mul (21/4))) (i4.const_mul 8)] at h
  simp only [Pi.sub_apply] at h
  rw [
    integral_sub (integrable_const (1:ℝ)) (i2.const_mul (21/4)),integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul,h2,h4] at h
  rw [show B^4 = (B^2)^2 by ring,hB] at h
  linarith only [h,mul_nonneg (sq_nonneg A) (sq_nonneg B),congrArg (fun x => A^2*x) hB,
    sq_nonneg A]

/-- Entropy controls the actual product of the two moduli in the
two-dimensional relative sphere calculation. -/
theorem weighted_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {q x y : ℝ} (hq : 0 < q) (hq1 : q < 1) (hq' : ((a:ℝ)+b)*q = a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : q*x^2 + (1-q)*y^2 = 1) :
    x^a*y^b ≤ exp (-((a:ℝ)+b)*(q*x^2-q)^2) := by
  rcases hx.eq_or_lt with h|hx
  · rw [← h,zero_pow ha.ne',zero_mul]
    exact (exp_pos _).le
  rcases hy.eq_or_lt with h|hy
  · rw [← h,zero_pow hb.ne',mul_zero]
    exact (exp_pos _).le
  have hq2 : 0 < 1-q := sub_pos.mpr hq1
  have hd : 0 < q*x^2 := by positivity
  have hd1 : q*x^2 < 1 := by linarith only [he,mul_pos hq2 (sq_pos_of_pos hy)]
  have h := entropy hq hq1 hd hd1
  rw [show 1-q*x^2 = (1-q)*y^2 by linarith only [he],
    log_mul hq.ne' (sq_pos_of_pos hx).ne', log_mul hq2.ne' (sq_pos_of_pos hy).ne',
    log_pow,log_pow] at h
  norm_num at h
  rw [← log_le_iff_le_exp (by positivity : 0 < x^a*y^b),
    log_mul (pow_pos hx a).ne' (pow_pos hy b).ne',log_pow,log_pow]
  have h₁ : 0 < (a:ℝ)+b := by positivity
  linarith only [mul_le_mul_of_nonneg_left h h₁.le,
    congrArg (fun r => r*log x) hq',congrArg (fun r => r*log y) hq']

end Strichartz.Free.Stability
