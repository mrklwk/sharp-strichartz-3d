module

public import Strichartz.Finite30DegreeWeights
import all Strichartz.Finite30DegreeWeights
public import Strichartz.Finite30DegreeColumn
import all Strichartz.Finite30DegreeColumn

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite30
open Free.Stability.Hermite

theorem tests_of_column (r : Row) (u : Bin) (a b : ℕ)
    (he : 0 < fee r a b) (hc : col u a b (fee r a b) (rowCost r a b) = true) :
    tests a b (rowCost r a b) = true := by
  have hv := (Bool.and_eq_true_iff.mp hc).1
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  apply decide_eq_true
  intro hh
  by_cases hx : i=0 ∧ j=0 ∨ i=a ∧ j=b
  · simpa only [rowCost,if_pos hx] using he
  · have hy : valid i j ∧ valid (a-i) (b-j) := by tauto
    have hp := (of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp hv) i hi)) j hj)) hy
    exact (by norm_num [mass] : (0:ℤ) < mass).trans hp

theorem central_of_degree (r : Row) (hr : r.check = true) (L H : ℕ → ℤ)
    (hL : DegreeLowers r L H) (N a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : 5 ≤ a+b)
    (he : 0 < fastFee r a b)
    (hc : degreeColumnCheck packedBin a b (fastFee r a b) (degreeCost r L H (a+b)) = true) :
    central (bin N) (exportData r) a b = true := by
  have he' : 0 < fee r a b := by simpa only [fastFee_eq] using he
  have hc' : degreeColumnCheck packedBin a b (fee r a b) (degreeCost r L H (a+b)) = true := by
    simpa only [fastFee_eq] using hc
  have hC : packedBin.C = Nat.choose := by
    change choose = Nat.choose
    exact funext fun n => funext (choose_eq n)
  have hcol := col_of_degree packedBin hC a b ha hb hn (fee r a b)
    (degreeCost r L H (a+b)) (rowCost r a b)
    (fun i hi j hj hv => degreeCost_le r L H hL a b i j hi hj hv.1 hv.2) hc'
  rw [central_packed r hr]
  exact Bool.and_eq_true_iff.mpr ⟨tests_of_column r packedBin a b he' hcol,
    Bool.or_eq_true_iff.mpr (Or.inl hcol)⟩

end Strichartz.Med.Finite30
