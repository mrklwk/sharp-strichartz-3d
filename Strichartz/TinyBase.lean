module

public import Strichartz.TinyShort
import all Strichartz.TinyShort

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A Boolean check restricted to one order of the two degrees. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000


def ordered (j : ℕ) : Bool :=
  (List.range 15).all fun d =>
    (List.range (d/2+1)).all fun b => cachedAt j (d-b) b

theorem tiny_of_base (j : Fin 11) (h : ordered j.val = true) : (row j.val).Tiny := by
  apply tiny_of_ordered
  intro a b hl hu
  simp only [ordered,List.all_eq_true,List.mem_range] at h
  have hh := h (a+b) (by omega) b (by omega)
  rw [Nat.add_sub_cancel,cachedAt,Bareiss.cachedQ_eq] at hh
  exact Good.of_test hh

end Strichartz.Free.Stability.Hermite.Squares
