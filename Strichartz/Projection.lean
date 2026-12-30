module

public import Mathlib.Analysis.Complex.Exponential
import all Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
import all Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Scalar comparisons for the planar Gaussian projection in three dimensions

These are the tangent, exponential and final scalar tests in
cert/gaussian/projection.py. The inputs to the final theorem are the
scalar consequences of the analytic estimates. The spectral matrix
estimate and the level-set comparison are separate analytic tasks.
-/

namespace Strichartz.Projection

noncomputable section

def A : ℝ := 9/100
def β : ℝ := 1321/100000
def C : ℝ := (1 - A)^2 + β
def slope : ℝ := (4 - 14*A + 10*(A^2 + β))/3

/-- An exact decomposition at 113/84 gives a positive linear remainder
and a square times a positive polynomial on the entire half-line. -/
private def Q (x : ℝ) : ℝ :=
  6393*x^6 + 419807/14*x^5 + 69217011/784*x^4 +
  7647909797/49392*x^3 + 3000359454191/16595712*x^2 +
  19182454319143/232339968*x + 396639401293843/16728477696

theorem slope_pos : 0 < slope := by norm_num [slope, A, β]

/-- Tangency for every nonnegative cube-root variable x. -/
theorem tangent (x : ℝ) (hx : 0 ≤ x) :
    C + slope * (x^3 - 1) ≤ x^4 - 2*A*x^7 + (A^2 + β)*x^10 := by
  have hQ : 0 < Q x := by unfold Q; positivity
  apply sub_nonneg.mp
  calc
    0 ≤ (x - 1)^2 *
      ((x - 113/84)^2 * Q x + 33309445631479/153692888832*x +
       1068446161179725/118036138622976) / 300000 := by positivity
    _ = _ := by unfold Q C slope A β; ring

def u : ℝ := 18784/100000
def b : ℝ := 191/639

/-- Both exponential tests follow from one enclosure. -/
private theorem exp_enclosure :
    225276/100000 < Real.exp (1-u) ∧ Real.exp (1-u) < 225278/100000 := by
  have hu : 0 ≤ 1-u := by norm_num [u]
  have hx : |1-u| ≤ 1 := by rw [abs_of_nonneg hu]; norm_num [u]
  have h := Real.exp_bound hx (n := 10) (by decide)
  rw [abs_le, abs_of_nonneg hu] at h
  norm_num [u, Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

/-- The area of the model distribution exceeds the required area. -/
theorem area : 1 / b < (Real.exp (1-u) - 2*(1-u))/u := by
  apply (lt_div_iff₀ (show 0 < u by norm_num [u])).mpr
  have h := exp_enclosure.1
  unfold u b at *
  linarith

/-- Upper bound given by the integral of the model distribution. -/
def modelMass : ℝ := 2*b^2 *
  ((u * Real.exp (1-u))^2 / 2 +
    (1-u)/u * (Real.exp (2-2*u)*(2*u^2+2*u+1)/4 - 5/4))

theorem mass_lt : modelMass < 468/1000 := by
  have he : Real.exp (2-2*u) = (Real.exp (1-u))^2 := by
    rw [show (2-2*u : ℝ) = (1-u)+(1-u) by ring, Real.exp_add, sq]
  have hs := pow_le_pow_left₀ (Real.exp_pos (1-u)).le exp_enclosure.2.le 2
  unfold modelMass
  rw [he]
  unfold u b at *
  linarith only [hs]

/-- Sixth powers remove fractional exponents from the interpolation estimate. -/
theorem interpolation {D F : ℝ} (hD : 0 ≤ D) (hD' : D ≤ modelMass)
    (hF : F^6 ≤ (5/3 : ℝ)^3/4 * ((1+D)/2)^4) : F < 834/1000 := by
  have h1 : (1+D)/2 ≤ 734/1000 := by linarith only [hD', mass_lt]
  have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ (1+D)/2) h1 4
  by_contra! h
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 834/1000) h 6
  linarith only [h2, h3, hF]

def coeff (D : ℝ) : ℝ := (71057/100000 + 32138/100000)*D + 7753/10000*(1-D)

def upper (W D F : ℝ) : ℝ :=
  coeff D * (1-A*W)^2 + 511/1000*(W-1) + β*F*W^2

private theorem upper_le (W : ℝ) {D F : ℝ}
    (hD : D ≤ 468/1000) (hF : F ≤ 834/1000) :
    upper W D F ≤ upper W (468/1000) (834/1000) := by
  have hc : coeff D ≤ coeff (468/1000) := by unfold coeff; linarith
  have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg (1-A*W))
  have h2 := mul_le_mul_of_nonneg_right hF (sq_nonneg W)
  unfold upper β
  linarith only [h1, h2]

/-- If 1 ≤ r ≤ c, the cubic difference dominates 3(c−r). -/
private theorem cube_gap {r c : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ c) :
    3 * (c-r) ≤ c^3 - r^3 := by
  have hc := h1.trans h2
  have hq : 3 ≤ c^2 + c*r + r^2 := by
    linarith only [hc, h1, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h1),
      sq_nonneg (c-1), sq_nonneg (r-1)]
  linarith only [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h2)]

/-- We can use a rational upper bound on the cube root of 1000/639.
The polynomial difference decreases on this slightly larger interval. -/
theorem strict_reverse {W r : ℝ} (hlo : 1 ≤ W) (hhi : W ≤ 1000/639)
    (hr : r^3 = W) : upper W (468/1000) (834/1000) < r*C := by
  have hr0 : 0 ≤ r := by
    by_contra! hn
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hn.le, hr, hlo]
  have hr1 : 1 ≤ r := by
    by_contra! hn
    have hq := mul_nonneg (sub_nonneg.mpr hn.le) (sq_nonneg r)
    have hq' := mul_nonneg (sub_nonneg.mpr hn.le) hr0
    linarith only [hr, hlo, hn, hq, hq']
  have hr2 : r ≤ 11611/10000 := by
    by_contra! hn
    have hq := cube_gap (show (1 : ℝ) ≤ 11611/10000 by norm_num) hn.le
    linarith only [hr, hhi, hq, hn]
  have hgap := cube_gap hr1 hr2
  have hs := pow_le_pow_left₀ hr0 hr2 6
  rw [← hr]
  unfold upper coeff C A β
  linarith only [hr2, hgap, hs]

/-- Conditional form of the projection conclusion. The hypotheses inside
the tests are needed only under the contradiction assumption T ≥ .639.
Here D is the mass at difference degree zero, F the normalized product
moment, W = 1/T and r its cube root. -/
theorem projection_lt {T : ℝ} (hT : T ≤ 1)
    (tests : 639/1000 ≤ T → ∃ W r D F : ℝ,
      T*W = 1 ∧ r^3 = W ∧ 0 ≤ D ∧ D ≤ modelMass ∧
      F^6 ≤ (5/3 : ℝ)^3/4 * ((1+D)/2)^4 ∧ r*C ≤ upper W D F) :
    T < 639/1000 := by
  by_contra! hn
  obtain ⟨W, r, D, F, hW, hr, hD, hD', hF, htest⟩ := tests hn
  have hp : 0 < T := by linarith
  have hlo : 1 ≤ W := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hW, hT]
  have hhi : W ≤ 1000/639 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hW, hn]
  have hu := upper_le W (hD'.trans mass_lt.le) (interpolation hD hD' hF).le
  exact (strict_reverse hlo hhi hr).not_ge (htest.trans hu)

end

end Strichartz.Projection
