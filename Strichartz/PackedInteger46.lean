module

public import Strichartz.Finite31IntegerLiterals
import all Strichartz.Finite31IntegerLiterals

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Compact candidate integers. Every arithmetic claim using them is checked
by the kernel; the encoder is not part of the trusted proof. -/
namespace Strichartz.Bareiss.Finite46
open Strichartz.Bareiss.Finite31

structure PackedTable where
  data : IntegerTable
  bits : ℕ

def PackedTable.get (t : PackedTable) (i : ℕ) : ℤ :=
  let z := ((t.data.get (i/16)).toNat >>> ((i%16)*t.bits)) % 2^t.bits
  if z%2=0 then Int.ofNat (z/2) else Int.negSucc (z/2)

private def exampleTable : PackedTable :=
  ⟨integerTable31% "0:12526",5⟩
example : exampleTable.get 0=7 := by decide +kernel
example : exampleTable.get 1=(-4) := by decide +kernel
example : exampleTable.get 2=6 := by decide +kernel

end Strichartz.Bareiss.Finite46
