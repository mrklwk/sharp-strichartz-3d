module

public import Strichartz.GaussianMoments
import all Strichartz.GaussianMoments

import all Init.Data.Nat.Fold

@[expose] public section

/-! The squared mass of a binomial distribution decreases with its
number of trials. These are the uniform high-degree constants used
in the weighted Hermite estimates. -/
noncomputable section
open Finset
namespace Strichartz.BinomialEnergy
open GaussianMoments

abbrev mass (q : ℝ) (n k : ℕ) := basis n k q

theorem mass_zero (q : ℝ) (n : ℕ) : mass q n 0 = (1-q)^n := by
  simp [mass,basis]

theorem mass_outside (q : ℝ) {n k : ℕ} (hk : n < k) : mass q n k = 0 := by
  simp [mass,basis,Nat.choose_eq_zero_of_lt hk]

theorem mass_succ (q : ℝ) (n k : ℕ) :
    mass q (n+1) (k+1) = q*mass q n k+(1-q)*mass q n (k+1) := by
  rcases lt_trichotomy k n with hk|hk|hk
  · unfold mass basis
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub]
    have he : n-k = (n-(k+1))+1 := by omega
    rw [he,pow_succ,pow_succ]
    ring
  · subst k
    simp [mass,basis,pow_succ,mul_comm]
  · rw [mass_outside q (by omega),mass_outside q hk,mass_outside q (by omega)]
    ring

def energy (q : ℝ) (n : ℕ) := ∑ k ∈ range (n+1), (mass q n k)^2

theorem convex_square {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (x y : ℝ) :
    (q*x+(1-q)*y)^2 ≤ q*x^2+(1-q)*y^2 := by
  nlinarith only [mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hq')) (sq_nonneg (x-y))]

theorem shifted_sum (q : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), (mass q n (k+1))^2 = energy q n-(mass q n 0)^2 := by
  have h := sum_range_succ' (fun k => (mass q n k)^2) (n+1)
  rw [sum_range_succ,mass_outside q (Nat.lt_succ_self n)] at h
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero] at h
  unfold energy
  linarith only [h]

theorem energy_succ_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    energy q (n+1) ≤ energy q n := by
  have hzero : (mass q (n+1) 0)^2 ≤ (1-q)*(mass q n 0)^2 := by
    rw [mass_zero,mass_zero,pow_succ (1-q) n,mul_pow]
    have h : (1-q)^2 ≤ 1-q := by nlinarith
    have hh := mul_le_mul_of_nonneg_left h (sq_nonneg ((1-q)^n))
    nlinarith only [hh]
  have hsum : (∑ k ∈ range (n+1), (mass q (n+1) (k+1))^2) ≤
      ∑ k ∈ range (n+1), (q*(mass q n k)^2+(1-q)*(mass q n (k+1))^2) := by
    apply sum_le_sum
    intro k hk
    rw [mass_succ]
    exact convex_square hq hq' _ _
  rw [sum_add_distrib,← mul_sum,← mul_sum,shifted_sum] at hsum
  unfold energy at ⊢
  rw [sum_range_succ']
  change _ ≤ energy q n
  change _ ≤ q*energy q n+(1-q)*(energy q n-(mass q n 0)^2) at hsum
  linarith only [hzero,hsum]

theorem energy_antitone {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) : Antitone (energy q) :=
  antitone_nat_of_succ_le (energy_succ_le hq hq')

theorem energy_three : energy (3/5) 3 = 1001/3125 := by
  norm_num [energy,mass,basis,sum_range_succ,Nat.choose]

theorem energy_eleven : energy (3/5) 11 < 9/50 := by
  norm_num [energy,mass,basis,sum_range_succ,Nat.choose]

theorem tail_three {n : ℕ} (hn : 3 ≤ n) : energy (3/5) n ≤ 1001/3125 := by
  rw [← energy_three]
  exact energy_antitone (by norm_num) (by norm_num) hn

theorem tail_eleven {n : ℕ} (hn : 11 ≤ n) : (5/3:ℝ)*energy (3/5) n < 3/10 := by
  have h := energy_antitone (q:=3/5) (by norm_num) (by norm_num) hn
  linarith only [h,energy_eleven]

end Strichartz.BinomialEnergy
