module

public import Strichartz.MedCache
import all Strichartz.MedCache

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Binomial and Krawtchouk values used by the integer tests. The
recursion multiplies the preceding polynomial by 1-X. -/
namespace Strichartz.Med
open Finset Polynomial Free.Stability.Hermite

theorem fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => simp [fac]
  | succ n ih => rw [Nat.factorial_succ,← ih,fac,Nat.fold_succ,mul_comm]; rfl

theorem choose_eq (n k : ℕ) : choose n k = n.choose k := by
  rw [choose]
  split
  · next h =>
    rw [fac_eq,fac_eq,fac_eq]
    have he := Nat.choose_mul_factorial_mul_factorial h
    rw [mul_assoc] at he
    exact Nat.div_eq_of_eq_mul_left (by positivity) he.symm
  · next h => exact (Nat.choose_eq_zero_of_lt (lt_of_not_ge h)).symm

theorem relation_eq (d i r : ℕ) : (krelation Nat.choose d i r:ℝ) = K d i r := by
  rw [← Kq_cast,Kq,krelation,sumI_eq]
  push_cast
  rfl

theorem layers_eq (N n d i r : ℕ) : ((layers N Nat.choose n).get d i r:ℝ) = K d i r := by
  induction n generalizing d i r with
  | zero =>
    simp only [layers,store_eq]
    split <;> simp_all only [relation_eq]
  | succ n ih =>
    simp only [layers]
    split
    · next h =>
      subst d
      simp only [cache_eq,step]
      split
      · next hi => subst i; simp only [Int.cast_natCast,K_first]
      · next hi =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        have hg : gen (n+1) (k+1) = gen n k - X * gen n k := by
          simp only [gen,Nat.succ_sub_succ_eq_sub,pow_succ (1-X:ℝ[X]) k]
          ring
        simp only [Int.cast_sub,ih]
        cases r with
        | zero => simp [K,hg]
        | succ r => simp only [Nat.succ_ne_zero,if_false,ih,K,hg,coeff_sub,coeff_X_mul]; rfl
    · exact ih _ _ _

theorem binC (N : ℕ) : (bin N).C = Nat.choose := by
  funext a b
  simp only [bin,cache_eq,choose_eq]

theorem binK (N d i r : ℕ) : ((bin N).K d i r:ℝ) = K d i r := by
  have hc : choose = Nat.choose := funext fun n => funext (choose_eq n)
  simp only [bin,cache_eq,hc,layers_eq]

theorem delta_le (x : ℤ) (h : 0 < x) : (mass:ℝ)^2 ≤ delta x * (x:ℝ) := by
  rw [delta,if_pos h]
  have hp : 0 < x.toNat := by omega
  have hm : mass^2 < (mass^2 / x.toNat + 1) * x.toNat :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have he : (x.toNat:ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg h.le
  rw [← he]
  exact_mod_cast hm.le

end Strichartz.Med
