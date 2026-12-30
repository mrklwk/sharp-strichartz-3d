module

public import Strichartz.TripleRecurSpan
import all Strichartz.TripleRecurSpan

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The power-sum multipliers shift precisely one ordinary coefficient.
The zero extension below makes the boundary cases explicit. -/
open Polynomial
namespace Strichartz.TripleBlock
noncomputable section

theorem entry_add₃ (p r : P₃) (a b c : ℕ) :
    entry (p + r) a b c = entry p a b c + entry r a b c := by
  simp only [entry,coeff_add]

theorem entry_scale₃ (w : ℂ) (p : P₃) (a b c : ℕ) :
    entry (const₃ w * p) a b c = w * entry p a b c := by
  simp only [entry,const₃,coeff_C_mul]

theorem entry_powerSum (k : ℕ) (p : P₃) (a b c : ℕ) :
    entry (powerSum k * p) a b c =
    (if k ≤ a then entry p (a-k) b c else 0) +
    (if k ≤ b then entry p a (b-k) c else 0) +
    (if k ≤ c then entry p a b (c-k) else 0) := by
  simp only [powerSum,add_mul,coeff_add,entry,coeff_C_mul,coeff_X_pow_mul']
  split_ifs <;> rfl

def lag (f : ℕ → ℂ) (k i : ℕ) := if k ≤ i then f (i-k) else 0

theorem entry_shift {n k : ℕ} (p : P₃) (f : ℕ → ℂ)
    (hp : ∀ a b c : ℕ, a+b+c+k = n → f a * f b * f c = entry p a b c)
    (a b c : ℕ) (hs : a+b+c = n) :
    entry (powerSum k * p) a b c =
      lag f k a * f b * f c + f a * lag f k b * f c + f a * f b * lag f k c := by
  rw [entry_powerSum]
  have h₁ : (if k ≤ a then entry p (a-k) b c else 0) = lag f k a * f b * f c := by
    unfold lag
    split
    · exact (hp _ _ _ (by omega)).symm
    · simp
  have h₂ : (if k ≤ b then entry p a (b-k) c else 0) = f a * lag f k b * f c := by
    unfold lag
    split
    · exact (hp _ _ _ (by omega)).symm
    · simp
  have h₃ : (if k ≤ c then entry p a b (c-k) else 0) = f a * f b * lag f k c := by
    unfold lag
    split
    · exact (hp _ _ _ (by omega)).symm
    · simp
  rw [h₁,h₂,h₃]

theorem recur_lag (f : ℕ → ℂ) (u v : ℂ)
    (hr : ∀ i : ℕ, ((i:ℂ)+1)*f (i+1) = u*f i + v*(if i=0 then 0 else f (i-1))) (i : ℕ) :
    (i:ℂ) * f i = u * lag f 1 i + v * lag f 2 i := by
  match i with
  | 0 => simp [lag]
  | 1 => simpa [lag] using hr 0
  | i+2 => simpa [lag,show 2 ≤ i+2 by omega,show 1 ≤ i+2 by omega,add_assoc,show (1:ℂ) + 1 = 2 by norm_num] using hr (i+1)

theorem recur_coeff (f : ℕ → ℂ) (u v : ℂ)
    (hr : ∀ i : ℕ, ((i:ℂ)+1)*f (i+1) = u*f i + v*(if i=0 then 0 else f (i-1)))
    {n : ℕ} (hn : 0 < n) (p r : P₃)
    (hp : ∀ a b c : ℕ, a+b+c+1 = n → f a * f b * f c = entry p a b c)
    (hr' : ∀ a b c : ℕ, a+b+c+2 = n → f a * f b * f c = entry r a b c)
    (a b c : ℕ) (hs : a+b+c = n) :
    f a * f b * f c = entry (const₃ (n:ℂ)⁻¹ *
      (const₃ u * (powerSum 1 * p) + const₃ v * (powerSum 2 * r))) a b c := by
  rw [entry_scale₃,entry_add₃,entry_scale₃,entry_scale₃,
    entry_shift p f hp a b c hs,entry_shift r f hr' a b c hs]
  rw [inv_mul_eq_div,eq_div_iff (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0),← hs]
  push_cast
  linear_combination
    f b * f c * (recur_lag f u v hr a) +
    f a * f c * (recur_lag f u v hr b) +
    f a * f b * (recur_lag f u v hr c)

end
end Strichartz.TripleBlock
