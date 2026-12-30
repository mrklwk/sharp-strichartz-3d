module

public import Strichartz.SharpTail
import all Strichartz.SharpTail
public import Strichartz.MedFinish
import all Strichartz.MedFinish
public import Strichartz.TinyLow
import all Strichartz.TinyLow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reduction of the entire planar stability statement to one closed Boolean. -/
namespace Strichartz.Free.Stability.Hermite
open Gauss

def finiteTests : Bool :=
  (List.range 11).all fun j => Squares.remaining j && (row j).centralCheck

theorem table_of_bool (h : finiteTests = true) : Table := by
  have hrow (j : Fin 11) : Squares.remaining j.val = true ∧ (row j).centralCheck = true :=
    Bool.and_eq_true_iff.mp ((List.all_eq_true.mp h) j.val (List.mem_range.mpr j.isLt))
  exact table_of_low (fun j => Squares.tiny_of_remaining j (hrow j).1)
    (fun j => Row.matrices_of_check j.val j.isLt (hrow j).2)

theorem planar_of_bool (h : finiteTests = true) {g : PlaneH} (hg : ‖g‖ = 1)
    (hd : D g < 29/200) :
    ∃ (a : ℂ) (G : PlaneH), Width a G ∧ 67/100 < overlap g G ∧
      29/66*(1-overlap g G) ≤ D g :=
  stable_of_two (table_of_bool h).two hg hd

theorem no_exception_of_bool (h : finiteTests = true) : ¬Exception :=
  no_exception (table_of_bool h).two

end Strichartz.Free.Stability.Hermite
