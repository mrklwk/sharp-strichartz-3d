module

public import Strichartz.SphIntRad
import all Strichartz.SphIntRad
public import Strichartz.SphIntMulDefs
import all Strichartz.SphIntMulDefs
public import Strichartz.SphBook
import all Strichartz.SphBook

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Scalar comparisons with integer arithmetic -/
namespace Strichartz.Free.Gauss.Zonal
open Cost

def price (a b c : Index) : Fr :=
  if c.2 > a.2 + b.2 then ⟨0,1⟩ else
  let v := fastAng a.2 b.2 c.2
  if v = 0 then ⟨0,1⟩ else
  ⟨(fastRad a b c * IntMul.fac c.2)^2 * v *
      (IntRad.den a.1 a.2 * IntRad.den b.1 b.2 * IntRad.den c.1 c.2),
    (fastDen a b c * IntMul.fac (2*c.2+1))^2 * fastDiv a.2 b.2 c.2⟩

def budget (A : Band) (f : Index → Fr) : Fr :=
  A.foldr (fun a s => (f a).plus s) ⟨0,1⟩

def invoice (p : Triple) (c : Index) : Fr :=
  budget p.1 fun a => budget p.2.1 fun b => price a b c

def checkPrice (t : Bid) : Bool :=
  let p := orient (job t)
  decide (0 < t.d) && decide (p.2.2.map Prod.snd).Nodup &&
    p.2.2.all fun c =>
      let v := invoice p c
      decide (mult t ^ 2 * v.a * t.d ≤ t.n * v.b)

end Strichartz.Free.Gauss.Zonal
