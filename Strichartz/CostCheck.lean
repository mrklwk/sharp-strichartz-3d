module

public import Strichartz.CostData
import all Strichartz.CostData
public import Mathlib.Tactic.Eval
import all Mathlib.Tactic.Eval

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Each partial sum is compared with a literal using kernel reduction.
The elaborator supplies candidate integer literals only. All of the
equalities and the final comparison are proved by the kernel. -/
namespace Strichartz.Cost.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def turn (g : Grid) := g.map Prod.swap
private def entries (g : Grid) := encode base g + encode base (turn g)

private theorem entries_append (s t : Grid) :
    entries (s++t) = entries s + entries t := by
  simp only [entries,turn,encode,List.map_append,List.sum_append]
  omega

private def low (s : Book) := stretch Q (s.bids.flatMap Bid.pairs)
private def high (s : Book) := stretch Q (s.tails.flatMap Tail.pairs)
private def rest (s : Book) := stretch Q [(s.lin,unit)] ++ diag s.squares

private theorem divide (s : Book) :
    encode base s.debit = encode base (low s) + encode base (turn (low s)) +
    entries (high s) + encode base (rest s) + encode base (turn (rest s)) := by
  have h (g : Grid) : encode base (symm g) = entries g := by
    simp only [entries,symm,turn,encode,List.map_append,List.sum_append]
  have he : stretch Q s.pay ++ diag s.squares = low s ++ high s ++ rest s := by
    simp only [Book.pay,low,high,rest,stretch,List.map_append,List.append_assoc]
  rw [Book.debit,h,he,entries_append,entries_append]
  unfold entries
  omega

private noncomputable def n0 : ℕ := eval% encode base (low book)
private theorem val0 : encode base (low book) = n0 := by decide +kernel

private noncomputable def n1 : ℕ := eval% encode base (turn (low book))
private theorem val1 : encode base (turn (low book)) = n1 := by decide +kernel

private noncomputable def n2 : ℕ := eval% entries (high book)
private theorem val2 : entries (high book) = n2 := by decide +kernel

private noncomputable def n3 : ℕ := eval% encode base (rest book)
private theorem val3 : encode base (rest book) = n3 := by decide +kernel

private noncomputable def n4 : ℕ := eval% encode base (turn (rest book))
private theorem val4 : encode base (turn (rest book)) = n4 := by decide +kernel

private noncomputable def n5 : ℕ := eval% encode base book.credit
private theorem val5 : encode base book.credit = n5 := by decide +kernel

private theorem final_check : check 10000 (n0+n1+n2+n3+n4) n5 = true := by decide +kernel
private theorem fees : book.bids.all Bid.good && book.tails.all Tail.good := by decide +kernel
private theorem from_size : decide (encode 1 book.debit < half) = true := by decide +kernel
private theorem to_size : decide (encode 1 book.credit < half) = true := by decide +kernel

theorem verified : book.ok = true := by
  rw [Book.ok,fees,from_size,to_size,divide,val0,val1,val2,val3,val4,val5,final_check]
  rfl

end Strichartz.Cost.Data
