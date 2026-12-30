module

public import Strichartz.MedCache
import all Strichartz.MedCache

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A perturbation estimate with integer bounds. Every entry of
the comparison matrix can differ by one from the scaled operator,
so an integer upper bound for the square root of the number of
entries suffices as a margin. -/
noncomputable section
namespace Strichartz.Med
open Finset Free.Stability.Hermite

theorem sum_comparison {I : Type} (s : Finset I) (x y : I → ℝ)
    {q e b : ℝ} (he : 0 < e) (hq : e < q)
    (hx : ∑ i ∈ s, x i ^ 2 ≤ (q-e)^2*b)
    (hy : ∑ i ∈ s, (y i-x i)^2 ≤ e^2*b) :
    ∑ i ∈ s, y i ^ 2 ≤ q^2*b := by
  have hl := sub_pos.mpr hq
  have hp := he.trans hq
  have h : ∑ i ∈ s, e*(q-e)*y i^2 ≤
      ∑ i ∈ s, (e*q*x i^2 + (q-e)*q*(y i-x i)^2) := by
    refine sum_le_sum fun i _ => ?_
    linarith only [sq_nonneg (e*x i-(q-e)*(y i-x i))]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  apply le_of_mul_le_mul_left _ (mul_pos he hl)
  linarith only [h,mul_le_mul_of_nonneg_left hx (mul_pos he hp).le,
    mul_le_mul_of_nonneg_left hy (mul_pos hl hp).le]

theorem near_sum {I J : Type} (S : Finset I) (T : Finset J)
    (X Y : I → J → ℝ) (u : J → ℝ) {e : ℝ}
    (he : (S.card:ℝ)*T.card ≤ e^2) (h : ∀ i ∈ S, ∀ j ∈ T, (Y i j - X i j)^2 ≤ 1) :
    ∑ i ∈ S, ((∑ j ∈ T, Y i j*u j) - (∑ j ∈ T, X i j*u j)) ^ 2 ≤
      e^2 * ∑ j ∈ T, u j^2 := by
  have hu : 0 ≤ ∑ j ∈ T, u j^2 := sum_nonneg fun j _ => sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hu)
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  simp only [← sum_sub_distrib,← sub_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_ hu)
  simpa using sum_le_sum (h i hi)

def A (a b : ℕ) (w : Mat) (i : Index) (r : ℕ) : ℝ :=
  scale * Real.sqrt (delta (w i.1 i.2):ℝ) * Z a b i r / Real.sqrt mass

theorem perturbed (a b : ℕ) (w : Mat) (X : Index → ℕ → ℝ) {e : ℕ}
    (hep : 0 < e) (he : (a+1)*(b+1)*(min a b+1) ≤ e^2) (he' : e < scale)
    (hx : ∀ u : ℕ → ℝ, ∑ i ∈ box a b, (∑ r ∈ cols a b, X i r * u r)^2 ≤
      ((scale:ℝ)-e)^2 * ∑ r ∈ cols a b, u r^2)
    (ha : ∀ i ∈ box a b, ∀ r ∈ cols a b, (A a b w i r - X i r)^2 ≤ 1) :
    Medium.Contra a b mass (fun i => delta (w i.1 i.2)) := by
  intro u
  have hcard : ((box a b).card:ℝ)*(cols a b).card ≤ (e:ℝ)^2 := by
    rw [box,cols,card_product,card_range,card_range,card_range]
    exact_mod_cast he
  have ht := sum_comparison (box a b)
    (fun i => ∑ r ∈ cols a b, X i r * u r)
    (fun i => ∑ r ∈ cols a b, A a b w i r * u r)
    (by exact_mod_cast hep : (0:ℝ) < e) (by exact_mod_cast he' : (e:ℝ) < scale)
    (hx u) (near_sum _ _ _ _ _ hcard ha)
  have hmass : 0 < (mass:ℝ) := by norm_num [mass]
  have hscale : 0 < (scale:ℝ) := by norm_num [scale]
  have hf (i : Index) : (∑ r ∈ cols a b, A a b w i r * u r)^2 =
      (scale:ℝ)^2/mass * (delta (w i.1 i.2) * applyZ a b u i ^ 2) := by
    have hs : (∑ r ∈ cols a b, A a b w i r * u r) =
        (scale * Real.sqrt (delta (w i.1 i.2):ℝ) / Real.sqrt mass) * applyZ a b u i := by
      rw [applyZ,mul_sum]
      exact sum_congr rfl fun r _ => by unfold A; ring
    rw [hs,mul_pow,div_pow,mul_pow,Real.sq_sqrt hmass.le,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  simp only [hf,← mul_sum] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (scale:ℝ)^2/mass by positivity)
  exact ht.trans_eq (by field_simp)

end Strichartz.Med
