module

public import Strichartz.SphProduct
import all Strichartz.SphProduct

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Integer evaluation of the product coefficient

The largest trace depth in each input and the largest restoration depth
in the output supply one common denominator. Separate the two signs by
the parity of the combined trace depth.
-/
namespace Strichartz.Free.Gauss.Zonal

namespace IntMul

def traceDen (d n : ℕ) : ℕ :=
  Nat.rec 1 (fun k v => v * (4 * ((4*(k+1)+4*(d-2*(k+1))+2)*(k+1)))) n

def betaDen (c n : ℕ) : ℕ :=
  Nat.rec 1 (fun k v => v * (4 * ((4*(k+1)+4*c+2)*(k+1)))) n

def fac (n : ℕ) : ℕ := Nat.rec 1 (fun k v => (k+1)*v) n

def bin (m n : ℕ) := fac (m+n) / (fac m * fac n)

def den (a b c i j : ℕ) :=
  traceDen a i * traceDen b j * betaDen c ((a-2*i+(b-2*j)-c)/2)

end IntMul
open IntMul

def fastDiv (a b c : ℕ) :=
  traceDen a (a/2) * traceDen b (b/2) * betaDen c ((a+b-c)/2)

namespace IntMul

def number (a b c i j : ℕ) :=
  let m := a-2*i
  let n := b-2*j
  if c ≤ m+n then (fastDiv a b c / den a b c i j) * bin m n else 0

def loop (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i v => v + f i) n

def part (a b c ε : ℕ) : ℕ :=
  loop (a/2+1) fun i => loop (b/2+1) fun j =>
    if (i+j)%2 = ε then number a b c i j else 0

end IntMul

def fastAng (a b c : ℕ) : ℕ :=
  if c ≤ a+b ∧ c%2 = (a+b)%2 then
    let u := part a b c 0
    let v := part a b c 1
    (u-v)+(v-u)
  else 0

end Strichartz.Free.Gauss.Zonal
