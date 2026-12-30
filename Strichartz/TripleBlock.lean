module

public import Strichartz.MedBareiss
import all Strichartz.MedBareiss
public import Strichartz.MedBin
import all Strichartz.MedBin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact homogeneous three-copy projection blocks for line data.
The coefficient at X^a Y^b Z^c in (X+Y+Z)^(n-2k)(XY+XZ+YZ)^k
is computed by first selecting the l factors of YZ, then separating
the X and Y+Z factors. Gram formation and elimination use integers. -/
namespace Strichartz.TripleBlock
open Med Bareiss

def x (i : ℕ) : ℚ :=
  match i with
  | 3 => 2/9
  | 4 => 29/100
  | 5 => 36/100
  | 6 => 26/100
  | 7 => 37/100
  | 9 => 36/100
  | _ => 2/5

def pair (i j : ℕ) : ℚ :=
  if i = 0 then (if j = 0 then 0 else x j) else
  if j = 0 then x i else 33/2 * (2/5-x i) * (2/5-x j)

def d (a b c : ℕ) : ℚ :=
  if a = 0 then pair b c else
  if b = 0 then pair a c else
  if c = 0 then pair a b else 0

def bad (i : ℕ) : Bool := i == 1 || i == 2
def forbidden (a b c : ℕ) : Bool := bad a || bad b || bad c

def q (a b c : ℕ) : ℚ :=
  if forbidden a b c then 1 else -(d a b c)/(1-d a b c)

def D : ℕ := 575571639511546392295234691033410629029681599824

def w (a b c : ℕ) : ℤ :=
  let t := q a b c
  t.num * (D / t.den : ℕ)

abbrev Col (n : ℕ) := Fin (n / 2 + 1)

def row (n a b c k : ℕ) : ℤ :=
  sumI (k+1) fun l =>
    if k-l ≤ a ∧ l ≤ b ∧ l ≤ c then
      ↑(choose k l * choose (n-2*k) (a-(k-l)) * choose (b+c-2*l) (b-l))
    else 0

def M (n : ℕ) : ZMat (Col n) := fun i j =>
  sumI (n+1) fun a => sumI (n-a+1) fun b =>
    let c := n-a-b
    let t := w a b c
    if t = 0 then 0 else
      t * ↑(fac a * fac b * fac c) * row n a b c i * row n a b c j

def check (n : ℕ) : Bool := run (M n) 1 (List.finRange _)

end Strichartz.TripleBlock
