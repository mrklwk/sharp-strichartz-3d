module

public import Strichartz.OuterKraw
import all Strichartz.OuterKraw

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Two ends of the Krawtchouk energy distribution. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Outer
open Finset

def energy (u : Plan) (n b : ℕ) := 2*total u n b/4^n
def q (n b k : ℕ) := 4*mass n b k/4^n
def D (n b : ℕ) := ((n:ℝ)-2*b)^2

theorem q_nn (n b k : ℕ) : 0 ≤ q n b k :=
  div_nonneg (mul_nonneg (by norm_num) (mass_nn _ _ _)) (by positivity)

theorem q_zero (n b : ℕ) : q n b 0 = p n b ^ 2 := by
  rw [q,mass,K_first,Nat.choose_zero_right,Nat.cast_one,p,div_pow,mul_pow,← pow_mul,
    Nat.mul_comm n 2,pow_mul]
  norm_num

theorem q_one {n : ℕ} (b : ℕ) (hn : 1 ≤ n) : q n b 1*n = p n b ^ 2*D n b := by
  rw [← q_zero,q,q,mass,mass,K_first,Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,D]
  have h := congrArg (·^2) (K_one n b hn)
  field_simp
  linarith only [h]

theorem q_three {n : ℕ} (b : ℕ) (hn : 96 ≤ n) (hd : D n b ≤ 5.9*n) :
    q n b 3 ≤ 8/5*q n b 1 := by
  have hn' : (96:ℝ) ≤ n := by exact_mod_cast hn
  have hc : (n.choose 3:ℝ)*6=n*(n-1:ℝ)*(n-2:ℝ) := by
    have h₁ := Nat.choose_succ_right_eq n 1
    have h₂ := Nat.choose_succ_right_eq n 2
    rw [Nat.choose_one_right] at h₁
    have g : n.choose 3*6=n*(n-1)*(n-2) := by
      rw [← h₁,show (6:ℕ)=3*2 by decide,← mul_assoc,← show 2+1=3 by decide,h₂];ring
    have h := congrArg (Nat.cast (R:=ℝ)) g
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)] at h
    exact_mod_cast h
  have h : (D n b-3*n+2)^2 ≤ 48/5*((n-1:ℝ)*(n-2)) := by
    have nn : 0 ≤ D n b := sq_nonneg _
    nlinarith only [mul_nonneg nn (sub_nonneg.mpr hd),
      mul_nonneg nn (show (0:ℝ) ≤ n-40 by linarith),sq_nonneg ((n:ℝ)-96),hn',nn]
  have he := congrArg (·^2) (K_three n b (by omega))
  change ((n-1:ℝ)*(n-2)*K n 3 b)^2 = ((D n b-3*n+2)*K n 1 b)^2 at he
  rw [q,q,mass,mass,Nat.choose_one_right,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (n-1:ℝ)*(n-2)*6 by
    have : (0:ℝ) < n-1 := by linarith
    have : (0:ℝ) < n-2 := by linarith
    positivity)
  linarith only [congrArg (fun x => x*((n-1:ℝ)*(n-2))*K n 3 b^2) hc,
    congrArg ((n:ℝ)*·) he,
    mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)*K n 1 b^2 by positivity)]

theorem cut_bound (u : Plan) (n b m : ℕ) (M : ℝ) (hm : 2*m ≤ n)
    (hu : ∀ k, m ≤ k → (u.price k:ℝ) ≤ M) :
    energy u n b ≤ M*p n b + ∑ k ∈ range m, q n b k*(u.price k-M) := by
  let F (k : ℕ) := if k < m then mass n b k * (u.price k-M) else 0
  have he : ∑ k ∈ range (n+1), F k = ∑ k ∈ range m, mass n b k*(u.price k-M) := by
    unfold F
    rw [← sum_filter,show (range (n+1)).filter (fun k => k < m)=range m by ext;simp;omega]
  have hr : (∑ k ∈ range (n+1), F (n-k)) = ∑ k ∈ range (n+1), F k := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect F (n+1)
  have h : total u n b ≤ ∑ k ∈ range (n+1), (mass n b k*M + F k + F (n-k)) := by
    refine sum_le_sum ?_
    intro k hk
    have hk' := mem_range_succ_iff.mp hk
    by_cases h : k < m
    · simp only [F,if_pos h,if_neg (show ¬n-k<m by omega),min_eq_left (show k ≤ n-k by omega)]
      exact le_of_eq (by ring)
    by_cases hs : n-k < m
    · simp only [F,if_neg h,if_pos hs,min_eq_right (show n-k ≤ k by omega),mass_sym n b k hk']
      exact le_of_eq (by ring)
    simp only [F,if_neg h,if_neg hs,add_zero]
    exact mul_le_mul_of_nonneg_left (hu _ (by omega)) (mass_nn _ _ _)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,mass_total,hr,he] at h
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : (0:ℝ) ≤ 4^n)).trans_eq ?_
  simp only [q,div_mul_eq_mul_div,← sum_div,mul_assoc,← mul_sum,p]
  rw [show (4:ℝ)^n=2^n*2^n by rw [← mul_pow];norm_num]
  field_simp
  ring

end Strichartz.Free.Stability.Hermite.Outer
