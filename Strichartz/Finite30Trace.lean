module

public import Strichartz.FiniteNextTrace
import all Strichartz.FiniteNextTrace
public import Strichartz.FiniteNextGuard
import all Strichartz.FiniteNextGuard

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Signed packing for exact local elimination certificates. -/
namespace Strichartz.Bareiss.Finite30

def digit (word bits index : ℕ) : ℤ :=
  let a := (word / (2^bits)^index) % 2^bits
  if a%2=0 then (a/2:ℕ) else -((a/2:ℕ):ℤ)-1

def unpack (p bits word : ℕ) (i j : ℕ) : ℤ :=
  if p ≤ i ∧ p ≤ j then
    let r := max (i-p) (j-p)
    let t := min (i-p) (j-p)
    digit word bits (r*(r+1)/2+t)
  else 0

end Strichartz.Bareiss.Finite30
