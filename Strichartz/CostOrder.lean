module

public import Strichartz.CostDigits
import all Strichartz.CostDigits

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
/-! # Simultaneous coefficient inequalities

Each place occupies 96 bits. We check that the difference has no
bit set in the highest position of any place. The sum of multiplicities
of each input is below 2^95, so every difference can be read separately.
-/
namespace Strichartz.Cost
def base : ℕ := 2^96
def half : ℕ := 2^95

def check (n a b : ℕ) : Bool :=
  let z := b - a
  let g := (base^n-1)*half/(base-1)
  decide (a ≤ b ∧ z < base^n ∧ (z &&& g) = 0 ∧ g*(base-1)+half=base^n*half)

private theorem carry {z g : ℕ} (hg : g % base = half) (h : z &&& g = 0) :
    z % base < half := by
  have he := congrArg (fun a : ℕ => a.testBit 95) h
  rw [Nat.testBit_and,Nat.zero_testBit] at he
  have hx := Nat.testBit_mod_two_pow g 96 95
  change (g%base).testBit 95 = _ at hx
  rw [hg] at hx
  have hx' : g.testBit 95 = true := by
    have H : (half.testBit 95) = true := by decide
    rw [H,show decide (95 < 96) = true by decide,Bool.true_and] at hx
    exact hx.symm
  have ha := Nat.testBit_mod_two_pow z 96 95
  change (z%base).testBit 95 = _ at ha
  have hh : (z%base).testBit 95 = false := by
    simp only [hx',Bool.and_true] at he
    rw [ha,he,Bool.and_false]
  rw [Nat.testBit_eq_decide_div_mod_eq] at hh
  have hu := Nat.mod_lt z (by decide : 0 < base)
  simp only [decide_eq_false_iff_not] at hh
  norm_num [base,half] at hu hh ⊢
  omega

private theorem shifted {z g : ℕ} (h : z &&& g = 0) :
    (z/base) &&& (g/base) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold base
  rw [← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_eq_div_pow,Nat.testBit_and,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight,← Nat.testBit_and,h,
    Nat.zero_testBit,Nat.zero_testBit]

private theorem le_aux (n : ℕ) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (s t : Bag) (hs : count s < half) (ht : count t < half) (z g : ℕ)
    (hz : z < base^n) (hg : g*(base-1)+half=base^n*half)
    (ha : z &&& g = 0) (he : pack base s + z = pack base t) :
    read p s ≤ read p t := by
  induction n generalizing s t p z g with
  | zero =>
    rw [pow_zero] at hz
    have hu : half ≤ base := by decide
    exact (read_eq (by decide : 1 < base) p s t (hs.trans_le hu) (ht.trans_le hu)
      (by omega)).le
  | succ n ih =>
    rw [pow_succ] at hz hg
    have h₀ : g % base = half := by
      generalize base^n = m at hg
      norm_num [base,half] at hg ⊢
      omega
    have h₁ : g/base*(base-1)+half = base^n*half := by
      have hh := Nat.mod_add_div g base
      rw [h₀] at hh
      generalize base^n = m at hg ⊢
      generalize g/base = i at hh ⊢
      norm_num [base,half] at hg hh ⊢
      linarith only [hh,hg]
    have h₂ := carry h₀ ha
    have h₃ := digit_count s
    have h₄ := digit_count t
    rw [pack_step,pack_step base t] at he
    have hd : digit s ≤ digit t ∧ pack base (drop s)+z/base=pack base (drop t) := by
      have hm := Nat.mod_add_div z base
      generalize pack base (drop s) = a at he ⊢
      generalize pack base (drop t) = b at he ⊢
      generalize z/base = q at hm ⊢
      generalize z%base = r at h₂ hm
      norm_num [base,half] at hm he hs ht h₂ ⊢
      omega
    rw [read_step p s,read_step p t]
    exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd.1) (hp 0))
      (ih _ (fun i => hp (i+1)) _ _ (by omega : count (drop s) < half)
        (by omega : count (drop t) < half) _ _ ((Nat.div_lt_iff_lt_mul
          (by decide : 0 < base)).mpr hz) h₁ (shifted ha) hd.2)

theorem read_le (n : ℕ) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (s t : Bag) (hs : count s < half) (ht : count t < half)
    (h : check n (pack base s) (pack base t) = true) : read p s ≤ read p t := by
  simp only [check,decide_eq_true_eq] at h
  obtain ⟨he,hz,ha,hg⟩ := h
  exact le_aux n p hp s t hs ht _ _ hz hg ha (Nat.add_sub_of_le he)

end Strichartz.Cost
