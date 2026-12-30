module

public import Strichartz.TripleBlockGram
import all Strichartz.TripleBlockGram
public import Strichartz.TripleBlockCheck
import all Strichartz.TripleBlockCheck

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Ordinary coefficients of three-variable invariant basis vectors.
The variables of the nested polynomial ring are X, Y, Z from the
outside in. All coefficient identities hold at every degree. -/
open Finset Polynomial
namespace Strichartz.TripleBlock
noncomputable section

abbrev P₁ := Polynomial ℂ
abbrev P₂ := Polynomial P₁
abbrev P₃ := Polynomial P₂

def basis (n k : ℕ) : P₃ :=
  (C (X * C X) + X * C (X + C X)) ^ k * (X + C (X + C X)) ^ (n-2*k)

def entry (p : P₃) (a b c : ℕ) : ℂ := ((p.coeff a).coeff b).coeff c

private theorem yz (l r b c : ℕ) (hr : r+2*l = b+c) :
    ((((X * C X)^l * (X + C X)^r : P₂).coeff b).coeff c) =
      if l ≤ b ∧ l ≤ c then (r.choose (b-l) : ℂ) else 0 := by
  rw [mul_pow,← C_pow,mul_assoc,coeff_X_pow_mul']
  by_cases hb : l ≤ b
  · rw [if_pos hb,coeff_C_mul,coeff_X_add_C_pow,← mul_assoc,← pow_add,coeff_mul_natCast]
    by_cases hc : l ≤ c
    · rw [if_pos ⟨hb,hc⟩,show l + (r - (b-l)) = c by omega,coeff_X_pow_self,one_mul]
    · rw [if_neg (by omega : ¬(l ≤ b ∧ l ≤ c)),Nat.choose_eq_zero_of_lt (by omega : r < b-l),
          Nat.cast_zero,mul_zero]
  · simp [hb]

private theorem term (n a b c k l : ℕ) (hs : a+b+c = n) (hk : 2*k ≤ n) (hl : l ≤ k) :
    entry ((C (X * C X) ^ l * (X * C (X + C X)) ^ (k-l) * (k.choose l : P₃))
      * (X + C (X + C X)) ^ (n-2*k)) a b c =
    (if k-l ≤ a ∧ l ≤ b ∧ l ≤ c then
      ↑(k.choose l * (n-2*k).choose (a-(k-l)) * (b+c-2*l).choose (b-l)) else (0:ℂ)) := by
  have hh : ∀ (u v : P₂) (f : P₃) (m : ℕ),
      (C u ^ l * (X * C v) ^ (k-l) * (m : P₃)) * f =
        (X ^ (k-l) * (C (u^l * v^(k-l)) * f)) * (m : P₃) := by
    intros
    rw [_root_.mul_pow X (C _ : P₃),map_mul,map_pow,map_pow]
    ring
  rw [hh,entry,coeff_mul_natCast,coeff_X_pow_mul']
  by_cases ha : k-l ≤ a
  · rw [if_pos ha,coeff_C_mul,coeff_X_add_C_pow,← mul_assoc,mul_assoc ((_ * _ : P₂)^l),← pow_add]
    by_cases ht : a-(k-l) ≤ n-2*k
    · rw [show k-l+(n-2*k-(a-(k-l))) = b+c-2*l by omega]
      simp only [coeff_mul_natCast,yz l (b+c-2*l) b c (by omega)]
      split_ifs <;> first | omega | (push_cast; ring)
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge ht)]
  · simp [ha]

theorem basis_entry (n a b c k : ℕ) (hs : a+b+c = n) (hk : 2*k ≤ n) :
    entry (basis n k) a b c = (row n a b c k : ℂ) := by
  rw [basis,_root_.add_pow (C (X * C X) : P₃) (X * C (X + C X)) k,sum_mul,row_eq]
  simp only [entry,AddMonoidAlgebra.coeff_sum,_root_.sum_apply,Int.cast_sum]
  refine sum_congr rfl fun l hl => ?_
  simp only [Int.cast_ite,Int.cast_natCast,Int.cast_zero]
  exact
    term n a b c k l hs hk (Nat.le_of_lt_succ (mem_range.mp hl))

def poly (n : ℕ) (z : Col n → ℂ) : P₃ :=
  ∑ i, C (C (C (z i))) * basis n i

theorem poly_entry (n a b c : ℕ) (hs : a+b+c = n) (z : Col n → ℂ) :
    entry (poly n z) a b c = coeff n z a b c := by
  simp only [entry,poly,AddMonoidAlgebra.coeff_sum,_root_.sum_apply,coeff_C_mul,coeff]
  refine sum_congr rfl fun i _ => congrArg (z i * ·) ?_
  exact basis_entry n a b c i hs (by have := i.isLt; unfold Col at i; omega)

theorem low (n : ℕ) (h₀ : 3 ≤ n) (h₁ : n < 19) (z : Col n → ℂ) :
    0 ≤ ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      let c := n-a-b
      (q a b c : ℝ) * ↑(a.factorial * b.factorial * c.factorial) *
        ‖entry (poly n z) a b c‖^2 := by
  refine (weighted h₁ (checked n h₀ h₁) z).trans_eq ?_
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  dsimp only
  rw [poly_entry n a b _ (by simp at ha hb; omega)]

end
end Strichartz.TripleBlock
