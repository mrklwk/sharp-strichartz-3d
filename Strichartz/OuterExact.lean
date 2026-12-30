module

public import Strichartz.OuterPeak
import all Strichartz.OuterPeak

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! An integer recurrence for the finitely many possibly tight blocks. -/
namespace Strichartz.Free.Stability.Hermite.Outer

structure Band where
  peak : ℚ
  cap : ℚ
  M : ℕ
  R : ℕ
  P : ℕ
  N : ℕ
  E : ℕ
  F : ℕ
  G : ℕ

def excess (n b B k m : ℕ) (x y : ℤ) : List ℕ → ℤ
  | [] => 0
  | a::l =>
    (a-(B:ℤ))*m*y*y + excess n b B (k+1) (m*(n-k)/(k+1)) y
      (((n-2*(b:ℤ))*y-k*x)/(n-k:ℕ)) l

def inspect (u : Plan) (w : Band) (n b : ℕ) : Bool :=
  let T := (2:ℤ)^n
  let C := (choose n b:ℤ)
  let v := T-2*C
  let S := u.base*T*C + 2*excess n b u.base 0 1 0 C u.prices
  decide ((w.E*T + w.F*v)*(1000*v*T + 2*S) ≤ 1000*w.G*T*v*v)

def batch (u : Plan) (w : Band) (m l : ℕ) : Bool :=
  (List.range l).all fun k =>
    let n := m+k
    (List.range 22).all fun j => inspect u w n (n/2-10+j)

end Strichartz.Free.Stability.Hermite.Outer
