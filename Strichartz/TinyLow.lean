module

public import Strichartz.TinyBase
import all Strichartz.TinyBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Kernel evaluation of the first six distinct blocks in each row. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem checked0 : through 0 3 = true := by decide +kernel
theorem checked1 : through 1 3 = true := by decide +kernel
theorem checked2 : through 2 3 = true := by decide +kernel
theorem checked3 : through 3 3 = true := by decide +kernel
theorem checked4 : through 4 3 = true := by decide +kernel
theorem checked5 : through 5 3 = true := by decide +kernel
theorem checked6 : through 6 3 = true := by decide +kernel
theorem checked7 : through 7 3 = true := by decide +kernel
theorem checked8 : through 8 3 = true := by decide +kernel
theorem checked9 : through 9 3 = true := by decide +kernel
theorem checked10 : through 10 3 = true := by decide +kernel

theorem low (j : ℕ) (hj : j < 11) : through j 3 = true := by
  interval_cases j
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10

def remaining (j : ℕ) : Bool :=
  (List.range 11).all fun i =>
    let d := i+4
    (List.range (d/2+1)).all fun b => cachedAt j (d-b) b

theorem tiny_of_remaining (j : Fin 11) (h : remaining j.val = true) :
    (row j.val).Tiny := by
  apply tiny_of_ordered
  intro a b hl hu
  rcases le_or_gt (a+b) 3 with he|he
  · exact through_good (low j j.isLt) hl he
  simp only [remaining,List.all_eq_true,List.mem_range] at h
  have hh := h (a+b-4) (by omega) b (by omega)
  rw [show a+b-4+4-b = a by omega,cachedAt,Bareiss.cachedQ_eq] at hh
  exact Good.of_test hh

end Strichartz.Free.Stability.Hermite.Squares
