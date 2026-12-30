module

public import Strichartz.PlanarFinal
import all Strichartz.PlanarFinal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Remove the large executable caches before kernel checking a single block. -/
namespace Strichartz.Med.Finite30
open Free.Stability.Hermite

def directBin : Bin := ⟨choose, krelation choose⟩

theorem bin_direct (N : ℕ) : bin N = directBin := by
  have hc : choose = Nat.choose := funext fun n => funext (choose_eq n)
  have hC : (bin N).C = choose := (binC N).trans hc.symm
  have hK : (bin N).K = krelation choose := by
    funext d i r
    apply Int.cast_injective (α := ℝ)
    rw [binK, hc, relation_eq]
  exact congrArg₂ Bin.mk hC hK

def rowCost (r : Row) (a b : ℕ) (i j : ℕ) : ℤ :=
  if i=0 ∧ j=0 ∨ i=a ∧ j=b then fee r a b
  else if valid i j ∧ valid (a-i) (b-j) then
    wInt r.diag (line r.l r.lo) (line r.l r.hi) (r.read (i,j)) (r.read (a-i,b-j))
  else 0

theorem cost_eq (r : Row) (hr : r.check = true) (a b : ℕ) :
    costInt r a b = rowCost r a b := by
  funext i j
  simp only [costInt, W, export_read r hr, rowCost]
  rfl

def directCentral (r : Row) (a b : ℕ) : Bool :=
  let w := rowCost r a b
  tests a b w && (col directBin a b (fee r a b) w || matrix directBin a b w)

theorem central_direct (r : Row) (hr : r.check = true) (N a b : ℕ) :
    central (bin N) (exportData r) a b = directCentral r a b := by
  simp only [central, store_eq, binC, export_read r hr]
  change (tests a b (costInt r a b) &&
    (col (bin N) a b (fee r a b) (costInt r a b) ||
      matrix (bin N) a b (costInt r a b))) = _
  rw [cost_eq r hr, bin_direct]
  rfl

end Strichartz.Med.Finite30
