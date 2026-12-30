module

public import Strichartz.TinyCheck
import all Strichartz.TinyCheck

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Storage for the three families of integer Gram factors. The
rows are packed in 48-bit signed digits. Entries for the negative
difference are supplied by reversing the two indices. The last
coordinate block interchanges the circular variables. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000


inductive Store where
  | empty
  | node (k word : ℕ) (lt gt : Store)

def Store.find : Store → ℕ → ℕ
  | .empty,_ => 0
  | .node x w l h,k => if k=x then w else if k<x then l.find k else h.find k

def addr (i : Index) := i.1 * 16 + i.2
def order (i k : Index) := 256 * max (addr i) (addr k) + min (addr i) (addr k)

def pos (t : Tag) (sw : Bool) : ℕ :=
  match t with
  | none => 0
  | some (i,k) => if sw then order i.swap k.swap else order i k

def digit (w j : ℕ) : ℤ :=
  let a := w / 2^(48*j) % 2^48
  if a%2=0 then (a/2:ℕ) else -((a/2:ℕ):ℤ)

def decoded (s : Store) (width mult : ℕ) : Data :=
  { size := 2*width
    mult := mult
    coeff := fun t j => digit (s.find (pos t (decide (width ≤ j)))) (j%width) }

end Strichartz.Free.Stability.Hermite.Squares
