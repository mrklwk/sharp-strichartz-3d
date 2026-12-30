module

public import Strichartz.ScalarBlock55
import all Strichartz.ScalarBlock55

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Lift the two rounded comparisons to the desired estimate for a planar
block. The sums are over arbitrary finite sets, so reflection orbits can
be used in both sums. Use the multiplicity-weighted μ and A on an orbit. -/
noncomputable section
namespace Strichartz.Free.Stability.ScalarBlock
variable {ι κ : Type*}

lemma coeff (B M b m q t : ℝ) (hM : 0 < M) (hb : 0 < b)
    (hm : 0 ≤ m) (hq : q*b ≤ B*m) :
    m*q*t^2 ≤ B*((M*m*t)^2/(M^2*b)) := by
  have h : 0 < M^2*b := by positivity
  rw [← mul_div_assoc, le_div_iff₀ h]
  have hu := mul_le_mul_of_nonneg_left hq (show 0 ≤ M^2*m*t^2 by positivity)
  linarith only [hu]

/-- The parameters tr and err are integer ceilings cast to the reals.
Only their defining one-sided inequalities are needed. -/
theorem rounded (s : Finset ι) (E : Finset κ)
    (μ A d u H : ι → ℝ) (G : κ → ι → ℝ)
    (b m q t P tr err : κ → ℝ) (b₀ m₀ q₀ t₀ M B : ℝ)
    (hM : 0 < M) (hB : 0 < B)
    (ha : ∀ i ∈ s, 0 < A i) (hm : ∀ i ∈ s, 0 ≤ μ i)
    (hd : ∀ i ∈ s, B*μ i ≤ A i*d i)
    (hb : ∀ e ∈ E, 0 < b e) (hb₀ : 0 < b₀)
    (hm' : ∀ e ∈ E, 0 ≤ m e) (hm₀ : 0 ≤ m₀)
    (hq : ∀ e ∈ E, q e*b e ≤ B*m e) (hq₀ : q₀*b₀ ≤ B*m₀)
    (main : pair s μ H u = M*m₀*t₀ + ∑ e ∈ E, P e*m e*t e)
    (aux : ∀ e ∈ E, pair s μ (G e) u = M*m e*t e)
    (ht : ∀ e ∈ E, B*pair s A (G e) (G e) ≤ tr e*(M^2*b e))
    (he : ∀ e ∈ E, 8*(pair s A (G e) H - M*b e*P e)^2 ≤ err e*(M^2*b e))
    (trace : 8*(∑ e ∈ E, tr e) ≤ 7*B)
    (cost : pair s A H H + (∑ e ∈ E, err e) ≤ M^2*b₀ + ∑ e ∈ E, b e*P e^2) :
    m₀*q₀*t₀^2 + (∑ e ∈ E, m e*q e*t e^2) ≤ ∑ i ∈ s, μ i*d i*u i^2 := by
  have pos (e) (h : e ∈ E) : 0 < M^2*b e := mul_pos (sq_pos_of_pos hM) (hb e h)
  have tr' : (∑ e ∈ E, pair s A (G e) (G e) / (M^2*b e)) ≤ 7/8 := by
    apply le_trans (b:=(∑ e ∈ E, tr e) / B)
    · rw [div_eq_mul_inv (∑ e ∈ E, tr e), Finset.sum_mul]
      refine Finset.sum_le_sum fun e h => ?_
      rw [← div_eq_mul_inv, div_le_div_iff₀ (pos e h) hB, mul_comm _ B]
      exact ht e h
    · rw [div_le_div_iff₀ hB (by norm_num : (0:ℝ)<8)]
      linarith only [trace]
  have save (e) : M^2*b e*(P e/M)^2 = b e*P e^2 := by field_simp
  have off (e) : M^2*b e*(P e/M) = M*b e*P e := by field_simp
  have co' : pair s A H H +
      8*(∑ e ∈ E, (pair s A (G e) H - M^2*b e*(P e/M))^2 / (M^2*b e)) ≤
      M^2*b₀ + ∑ e ∈ E, M^2*b e*(P e/M)^2 := by
    simp only [save,off,Finset.mul_sum]
    apply le_trans _ cost
    refine add_le_add le_rfl (Finset.sum_le_sum fun e h => ?_)
    rw [← mul_div_assoc, div_le_iff₀ (pos e h)]
    exact he e h
  have repr : pair s μ H u = M*m₀*t₀ + ∑ e ∈ E, (P e/M)*(M*m e*t e) := by
    rw [main]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun e _ => ?_)
    field_simp
  have bd := block s E μ A H G (fun e => P e/M) (fun e => M^2*b e)
    (M^2*b₀) ha pos (mul_pos (sq_pos_of_pos hM) hb₀) tr' co' u
    (fun e => M*m e*t e) (M*m₀*t₀) repr aux
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left bd hB.le) _)
  · rw [mul_add,Finset.mul_sum]
    exact add_le_add (coeff _ _ _ _ _ _ hM hb₀ hm₀ hq₀)
      (Finset.sum_le_sum fun e h => coeff _ _ _ _ _ _ hM (hb e h) (hm' e h) (hq e h))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_div_assoc, div_le_iff₀ (ha i hi)]
    have hh := mul_le_mul_of_nonneg_right (hd i hi) (mul_nonneg (hm i hi) (sq_nonneg (u i)))
    linarith only [hh]

#print axioms rounded
end Strichartz.Free.Stability.ScalarBlock
