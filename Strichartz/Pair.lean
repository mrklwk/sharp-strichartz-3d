module

public import Mathlib.Data.Real.Basic
import all Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
import all Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
import all Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import all Mathlib.Topology.Algebra.InfiniteSum.Real

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Single and paired tests of Schmidt coefficients

The inputs are the scalar inequalities obtained from the maximizing equation,
orthogonality, and the choice of a maximal-purity splitting in Section 4 of
*The sharp Strichartz inequality in three dimensions*. Coefficients are exact.
-/

namespace Strichartz

/-- The one-term tests and the comparison of the two sums imply a first
lower bound for the largest squared Schmidt coefficient. Only the positive
Schmidt indices are included. The index type can be finite or infinite. -/
theorem schmidt_single {ι : Type*} [Nonempty ι] {w a : ι → ℝ} {ℓ M P : ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i)
    (hsingle : ∀ i, 3 * (1391/2000 : ℝ) * w i ^ 2 < (1 + 2*ℓ) * a i ^ 2)
    (hP : HasSum (fun i => w i ^ 2) P)
    (hM : HasSum (fun i => w i * a i) M) (hMP : M ≤ P) :
    543/1000 < ℓ := by
  by_contra! hℓ
  have hlt : ∀ i, w i ^ 2 < w i * a i := by
    intro i
    have hwlt : w i < a i := by
      by_contra! he
      have he2 : a i ^ 2 ≤ w i ^ 2 := (sq_le_sq₀ (ha i).le (hw i).le).mpr he
      have hi := mul_le_mul_of_nonneg_right hℓ (sq_nonneg (a i))
      linarith only [hsingle i, hi, he2, sq_nonneg (a i)]
    simpa only [sq] using mul_lt_mul_of_pos_left hwlt (hw i)
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact (not_lt_of_ge hMP) (hasSum_lt (fun i => (hlt i).le) (hlt j) hP hM)

/-- Data of the paired test. Here y² is the sum of the squared relative
weights after removing the leading term, b = a₁ / ℓ, and z is fixed by the
balance equation. The last inequality is the planar remainder bound. -/
structure SchmidtPair (ℓ t x D y b z : ℝ) : Prop where
  y_pos : 0 < y
  y_le : y ≤ t^2
  t_sq_lt : t^2 < 1
  b_pos : 0 < b
  z_pos : 0 < z
  x_nonneg : 0 ≤ x
  b_eq : b = 1-D+t^2*x
  balance : b+y^2*z = 1+y^2
  pair : (1391/2000)*(1/b+1/z)^2 < min 2 (1+ℓ*(1+y))
  remainder : t^2*x + (t^2*x)^2 ≤ z*y^2

namespace SchmidtPair
variable {ℓ t x D y b z : ℝ}

theorem D_eq (h : SchmidtPair ℓ t x D y b z) :
    D = t^2*x + (z-1)*y^2 := by
  linarith only [h.b_eq, h.balance]

/-- A convenient rational upper bound from the constant term of the minimum. -/
theorem reciprocal_sum_lt (h : SchmidtPair ℓ t x D y b z) :
    1/b + 1/z < 17/10 := by
  have hu := lt_of_lt_of_le h.pair (min_le_left _ _)
  by_contra! hn
  have hs := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 17/10)
    (le_trans (by norm_num : (0:ℝ) ≤ 17/10) hn)).mpr hn
  linarith only [hs, hu]

/-- The Cauchy inequality forces the relative tail to have small norm. -/
theorem y_lt_half (h : SchmidtPair ℓ t x D y b z) : y < 1/2 := by
  have hb := h.b_pos
  have hz := h.z_pos
  have hid : (1/b + 1/z) * (b + y^2*z) - (1+y)^2 =
      (b - y*z)^2 / (b*z) := by
    field_simp
    ring
  have hs := div_nonneg (sq_nonneg (b - y*z)) (mul_pos hb hz).le
  rw [h.balance] at hid
  have hu := mul_lt_mul_of_pos_right h.reciprocal_sum_lt
    (show 0 < 1+y^2 by linarith only [sq_nonneg y])
  by_contra! hy
  have hy1 := h.y_le.trans h.t_sq_lt.le
  have hprod := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy1)
  linarith only [hid, hs, hu, hprod, hy]

/-- The tangent to reciprocal at a positive c, with an explicit nonnegative error. -/
private theorem reciprocal_tangent {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    1/c + (c-v)*(1/c^2) ≤ 1/v := by
  have hid : 1/v - (1/c + (c-v)*(1/c^2)) = (c-v)^2 / (v*c^2) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [hid]
  exact div_nonneg (sq_nonneg (c-v)) (mul_pos hv (pow_pos hc 2)).le

/-- Using tangents at b = 1 and z = c avoids differentiating the paired
test with respect to z. The excess term is (c - z)(1/c² - y²). -/
theorem tangent_bound (h : SchmidtPair ℓ t x D y b z)
    {c : ℝ} (hzc : z ≤ c) (hc2 : c ≤ 2) :
    1 + 1/c + (c-1)*y^2 ≤ 1/b + 1/z := by
  have hc := h.z_pos.trans_le hzc
  have hy2 := (sq_le_sq₀ h.y_pos.le (by norm_num : (0:ℝ) ≤ 1/2)).mpr h.y_lt_half.le
  have hcSq := (sq_le_sq₀ hc.le (by norm_num : (0:ℝ) ≤ 2)).mpr hc2
  have hi := one_div_le_one_div_of_le (pow_pos hc 2) hcSq
  have hcoef : y^2 ≤ 1/c^2 := by linarith only [hy2, hi]
  have hprod := mul_nonneg (sub_nonneg.mpr hzc) (sub_nonneg.mpr hcoef)
  have hb := reciprocal_tangent h.b_pos (by norm_num : (0:ℝ) < 1)
  have hz := reciprocal_tangent h.z_pos hc
  linarith only [hb, hz, hprod, h.balance]

theorem z_gt (h : SchmidtPair ℓ t x D y b z) : 7/5 < z := by
  by_contra! hz
  have hp := h.tangent_bound hz (by norm_num)
  linarith only [hp, h.reciprocal_sum_lt, sq_nonneg y]

/-- Completing a square at y = 38/125 proves the strict scalar comparison. -/
private theorem strong_comparison (y : ℝ) :
    1 + 19/25 * (1+y) < (1391/2000)*(1 + 1/((31:ℝ)/20) + (31/20-1)*y^2)^2 := by
  linarith only [sq_nonneg (y-38/125), sq_nonneg y, sq_nonneg (y^2)]

theorem z_strong (h : SchmidtPair ℓ t x D y b z) (hl : ℓ ≤ 19/25) :
    31/20 < z := by
  by_contra! hz
  have hp := h.tangent_bound hz (by norm_num)
  have hp0 : 0 ≤ 1 + 1/((31:ℝ)/20) + (31/20-1)*y^2 := by
    linarith only [sq_nonneg y]
  have hs := (sq_le_sq₀ hp0 (hp0.trans hp)).mpr hp
  have he := mul_le_mul_of_nonneg_right hl (show 0 ≤ 1+y by linarith only [h.y_pos])
  have hu := lt_of_lt_of_le h.pair (min_le_right _ _)
  linarith only [hs, he, hu, strong_comparison y]

end SchmidtPair
end Strichartz
