module

public import Strichartz.FiniteNextGuard
import all Strichartz.FiniteNextGuard

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Equivalent low-degree data decoder with a fixed binary radix. -/
namespace Strichartz.Free.Stability.Hermite.Squares.Finite31

def digit (w j : ℕ) : ℤ :=
  let a := w / (2^48)^j % 2^48
  if a%2=0 then (a/2:ℕ) else -((a/2:ℕ):ℤ)

theorem digit_eq (w j : ℕ) : digit w j = Squares.digit w j := by
  simp only [digit,Squares.digit,pow_mul]

def decoded (s : Store) (width mult : ℕ) : Data :=
  { size := 2*width
    mult := mult
    coeff := fun t j => digit (s.find (pos t (decide (width ≤ j)))) (j%width) }

theorem decoded_eq (s : Store) (width mult : ℕ) : decoded s width mult = Squares.decoded s width mult := by
  have h : digit = Squares.digit := funext fun w => funext (digit_eq w)
  simp only [decoded,Squares.decoded,h]

end Strichartz.Free.Stability.Hermite.Squares.Finite31
