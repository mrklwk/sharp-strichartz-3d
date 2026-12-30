module

public import Strichartz.Finite30Packed
import all Strichartz.Finite30Packed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite30
open Free.Stability.Hermite

def radixMiddle (r : Row) (k : ℕ) :=
  r.floor + (((r.packed[k/96]?).getD 0 / (2^23)^(k%96)) % 2^23)

theorem radixMiddle_eq (r : Row) (k : ℕ) : radixMiddle r k = r.middle k := by
  simp only [radixMiddle,Row.middle,pow_mul]

def fastRead (r : Row) (i : Index) : Entry :=
  let d := i.1+i.2
  let j := min i.1 i.2
  let k := (d-1)^2/4+d+j
  if d < 8 then (r.low[if d=2 then 0 else k-3]?).getD (r.floor,r.diag)
  else if d < r.cutoff then (radixMiddle r (k-20),r.diag)
  else (r.c,r.diag)

theorem fastRead_eq (r : Row) (i : Index) : fastRead r i = r.read i := by
  simp only [fastRead,Row.read,radixMiddle_eq]

def fastFee (r : Row) (a b : ℕ) : ℤ :=
  edge r.l (fastRead r (a,b)).1 (a+b) (choose (a+b) b)

theorem fastFee_eq (r : Row) (a b : ℕ) : fastFee r a b = fee r a b := by
  simp only [fastFee,fee,choose_eq,fastRead_eq]

def fastCost (r : Row) (a b : ℕ) (i j : ℕ) : ℤ :=
  if i=0 ∧ j=0 ∨ i=a ∧ j=b then fastFee r a b
  else if valid i j ∧ valid (a-i) (b-j) then
    wInt r.diag (line r.l r.lo) (line r.l r.hi) (fastRead r (i,j)) (fastRead r (a-i,b-j))
  else 0

theorem fastCost_eq (r : Row) (a b : ℕ) : fastCost r a b = rowCost r a b := by
  funext i j
  simp only [fastCost,rowCost,fastFee_eq,fastRead_eq]

def fastCentral (r : Row) (a b : ℕ) : Bool :=
  let w := fastCost r a b
  tests a b w && (col packedBin a b (fastFee r a b) w || matrix packedBin a b w)

theorem central_fast (r : Row) (hr : r.check = true) (N a b : ℕ) :
    central (bin N) (exportData r) a b = fastCentral r a b := by
  rw [central_packed r hr]
  simp only [fastCentral,packedCentral,fastFee_eq,fastCost_eq]

end Strichartz.Med.Finite30
