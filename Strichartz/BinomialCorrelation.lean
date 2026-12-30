module

public import Strichartz.BinomialEnergy
import all Strichartz.BinomialEnergy
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import all Mathlib.Algebra.Order.BigOperators.Ring.Finset

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The diagonal polar Gaussian coefficient is a shifted correlation
of two binomial distributions. Cauchy--Schwarz and binomial smoothing
control all large radial degrees. -/
noncomputable section
open Finset
namespace Strichartz.BinomialEnergy

theorem energy_nonneg (q : ℝ) (n : ℕ) : 0 ≤ energy q n := sum_nonneg fun _ _ => sq_nonneg _

theorem sum_sq_le_energy (q : ℝ) (n : ℕ) (s : Finset ℕ) :
    (∑ k ∈ s, (mass q n k)^2) ≤ energy q n := by
  have h : (∑ k ∈ s, (mass q n k)^2) ≤ ∑ k ∈ s ∪ range (n+1), (mass q n k)^2 :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => sq_nonneg _)
  have he : energy q n = ∑ k ∈ s ∪ range (n+1), (mass q n k)^2 := by
    apply sum_subset subset_union_right
    intro k hk hk'
    rw [mass_outside q (by simp only [mem_range,not_lt] at hk'; omega)]
    norm_num
  rwa [← he] at h

theorem shifted_sq_le_energy (q : ℝ) (n l : ℕ) (s : Finset ℕ) :
    (∑ k ∈ s, (mass q n (k+l))^2) ≤ energy q n := by
  have h := sum_sq_le_energy q n (s.image fun k => k+l)
  rw [sum_image] at h
  · exact h
  · intro i hi j hj he
    change i+l = j+l at he
    omega

def correlation (q : ℝ) (n l : ℕ) :=
  ∑ k ∈ range (n+1), mass q n k*mass q (n+l) (k+l)

theorem correlation_sq (q : ℝ) (n l : ℕ) :
    (correlation q n l)^2 ≤ energy q n * energy q (n+l) := by
  have h := sum_mul_sq_le_sq_mul_sq (range (n+1)) (mass q n) (fun k => mass q (n+l) (k+l))
  change (correlation q n l)^2 ≤ energy q n * _ at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (shifted_sq_le_energy q (n+l) l (range (n+1))) (energy_nonneg q n))

theorem correlation_le_energy {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n l : ℕ) :
    correlation q n l ≤ energy q n := by
  have h := correlation_sq q n l
  have hm := mul_le_mul_of_nonneg_left
    (energy_antitone hq hq' (Nat.le_add_right n l)) (energy_nonneg q n)
  apply le_of_sq_le_sq _ (energy_nonneg q n)
  nlinarith only [h,hm]

/-- The explicit diagonal coefficient of the polar Gaussian weight. -/
def diagonal (q : ℝ) (n l : ℕ) :=
  ∑ j ∈ range (n+1), (n.choose j:ℝ)*((n+l).choose (j+l):ℝ)*
    q^(2*j+l)*(1-q)^(2*n-2*j)

theorem diagonal_eq_correlation (q : ℝ) (n l : ℕ) :
    diagonal q n l = correlation q n l := by
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  unfold mass GaussianMoments.basis
  rw [show 2*j+l = j+(j+l) by omega,
    show 2*n-2*j = (n-j)+(n-j) by omega,
    show n+l-(j+l) = n-j by omega,pow_add,pow_add]
  ring

theorem diagonal_tail {n l : ℕ} (hn : 3 ≤ n) :
    diagonal (3/5) n l ≤ 1001/3125 := by
  rw [diagonal_eq_correlation]
  exact (correlation_le_energy (by norm_num) (by norm_num) n l).trans (tail_three hn)


/-- Adjacent shifted binomial masses have an exact rational ratio. -/
theorem mass_shift_relation (q : ℝ) (n k : ℕ) :
    (k+1:ℝ)*mass q (n+1) (k+1) = q*(n+1:ℝ)*mass q n k := by
  have h : (n+1:ℝ)*(n.choose k:ℝ) = ((n+1).choose (k+1):ℝ)*(k+1:ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  unfold mass GaussianMoments.basis
  rw [Nat.succ_sub_succ_eq_sub,pow_succ q k]
  linear_combination -q^(k+1)*(1-q)^(n-k)*h

theorem mass_shift_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n k : ℕ)
    (hk : q*(n+1:ℝ) ≤ k+1) : mass q (n+1) (k+1) ≤ mass q n k := by
  have h := mass_shift_relation q n k
  have hm := mul_le_mul_of_nonneg_right hk
    (GaussianMoments.basis_nonneg hq hq' n k)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < k+1 by positivity)).mp
  nlinarith only [h,hm]

theorem correlation_shift_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n l : ℕ)
    (hl : q*(n+l+1:ℝ) ≤ l+1) : correlation q n (l+1) ≤ correlation q n l := by
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (GaussianMoments.basis_nonneg hq hq' n k)
  have h := mass_shift_le hq hq' (n+l) (k+l) (by push_cast; nlinarith)
  simpa only [Nat.add_assoc] using h

theorem diagonal_shift_le (n l : ℕ) (hl : 3*n ≤ 2*l+2) :
    diagonal (3/5) n (l+1) ≤ diagonal (3/5) n l := by
  simp_rw [diagonal_eq_correlation]
  apply correlation_shift_le (by norm_num) (by norm_num)
  have h : (3:ℝ)*n ≤ 2*l+2 := by exact_mod_cast hl
  linarith only [h]

theorem diagonal_shift_mono {n l k : ℕ} (hl : 3*n ≤ 2*l+2) (hk : l ≤ k) :
    diagonal (3/5) n k ≤ diagonal (3/5) n l := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (diagonal_shift_le n k (by omega)).trans ih

/-- All allowed polar degrees at least five have the required mean bound. -/
theorem diagonal_degree_five {n l : ℕ} (h : 5 ≤ 2*n+l) :
    diagonal (3/5) n l ≤ 9/25 := by
  by_cases hn : 3 ≤ n
  · exact (diagonal_tail hn).trans (by norm_num)
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn' with rfl|rfl|rfl
  · have hb := diagonal_shift_mono (n:=0) (l:=5) (by norm_num) (by omega : 5 ≤ l)
    exact hb.trans (by norm_num [diagonal,sum_range_succ,Nat.choose])
  · have hb := diagonal_shift_mono (n:=1) (l:=3) (by norm_num) (by omega : 3 ≤ l)
    exact hb.trans (by norm_num [diagonal,sum_range_succ,Nat.choose])
  · by_cases hl : l = 1
    · subst l
      norm_num [diagonal,sum_range_succ,Nat.choose]
    · have hb := diagonal_shift_mono (n:=2) (l:=2) (by norm_num) (by omega : 2 ≤ l)
      exact hb.trans (by norm_num [diagonal,sum_range_succ,Nat.choose])

/-- The even high-degree bound has the extra gap used in the variation. -/
theorem diagonal_degree_six {n l : ℕ} (h : 6 ≤ 2*n+l) :
    diagonal (3/5) n l ≤ 161/500 := by
  by_cases hn : 3 ≤ n
  · exact (diagonal_tail hn).trans (by norm_num)
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn' with rfl|rfl|rfl
  · have hb := diagonal_shift_mono (n:=0) (l:=5) (by norm_num) (by omega : 5 ≤ l)
    exact hb.trans (by norm_num [diagonal,sum_range_succ,Nat.choose])
  · have hb := diagonal_shift_mono (n:=1) (l:=3) (by norm_num) (by omega : 3 ≤ l)
    exact hb.trans (by norm_num [diagonal,sum_range_succ,Nat.choose])
  · have hb := diagonal_shift_mono (n:=2) (l:=2) (by norm_num) (by omega : 2 ≤ l)
    exact hb.trans (by norm_num [diagonal,sum_range_succ,Nat.choose])

end Strichartz.BinomialEnergy
