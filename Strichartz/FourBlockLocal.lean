module

public import Strichartz.FourBlockColumn
import all Strichartz.FourBlockColumn
public import Strichartz.HermiteExact
import all Strichartz.HermiteExact

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset Real

theorem choose2 (n : ℕ) : (n.choose 2:ℝ) = n*((n:ℝ)-1)/2 := by
  by_cases hn : 1 ≤ n
  · have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n 1)
    rw [Nat.choose_one_right,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hn] at h
    norm_num at h
    linarith only [h]
  rw [show n=0 by omega]
  norm_num

theorem K0 (n b : ℕ) : K n b 0 = 1 := by
  norm_num [← Kq_cast,Kq,sum_range_succ]

theorem K1 (n b : ℕ) (hb : b ≤ n) : K n b 1 = n-2*(b:ℝ) := by
  norm_num [← Kq_cast,Kq,sum_range_succ,Nat.cast_sub hb]
  ring

theorem K2 (n b : ℕ) (hb : b ≤ n) : K n b 2 = ((n-2*(b:ℝ))^2-n)/2 := by
  norm_num [← Kq_cast,Kq,sum_range_succ,choose2,Nat.cast_sub hb]
  ring

def energy (a b j : ℕ) (u : ℕ → ℂ) : ℝ :=
  ∑ i ∈ antidiagonal j, ‖synthesis a b u i‖^2

theorem cauchy (a b j : ℕ) (u : ℕ → ℂ) :
    K (a+b) b j ^ 2 * ‖synthesis a b u (0,0)‖^2 ≤
      ((a+b).choose j:ℝ) * energy a b j u := by
  have he := norm_sum_le (antidiagonal j) (fun i => (sign a b i:ℂ)*synthesis a b u i)
  rw [signed_sum] at he
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at he
  have ht := (pow_le_pow_left₀ (by positivity) he 2).trans
    (sum_mul_sq_le_sq_mul_sq (antidiagonal j) (fun i => |sign a b i|) (fun i => ‖synthesis a b u i‖))
  simpa only [mul_pow,sq_abs,sign_mass,energy] using ht

def t (n b : ℕ) := ((n:ℝ)-2*b)^2/n
def fee (n b : ℕ) := (1+t n b ^ 2)/2

theorem local_bound (a b : ℕ) (hn : 2 ≤ a+b) (u : ℕ → ℂ) :
    fee (a+b) b * ‖synthesis a b u (0,0)‖^2 ≤ energy a b 1 u + energy a b 2 u := by
  have h1 := cauchy a b 1 u
  have h2 := cauchy a b 2 u
  have hn' : 0 < ((a+b:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < a+b)
  have hp : 0 ≤ energy a b 2 u := sum_nonneg fun i _ => sq_nonneg _
  rw [K1 _ _ (by omega),Nat.choose_one_right] at h1
  rw [K2 _ _ (by omega),choose2] at h2
  unfold fee t
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h1 hn'.le,h2,mul_nonneg hn'.le hp]

end Strichartz.Free.Stability.Hermite.Four
