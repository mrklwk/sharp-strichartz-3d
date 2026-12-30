module

public import Strichartz.TinyCachedTable
import all Strichartz.TinyCachedTable
public import Strichartz.MedSwap
import all Strichartz.MedSwap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Simultaneous reflection of the two circular coordinates preserves
the correction kernels. Only one order of each pair of degrees needs a
matrix test. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000


def swapP (p : Pair) : Pair := (p.1.swap,p.2.swap)

theorem valid_swap (i : Index) : valid i.swap ↔ valid i := by
  rcases i with ⟨a,b⟩
  simp only [valid,Prod.swap_prod_mk,Prod.mk.injEq,max_comm a b,and_comm]

theorem active_swap (p : Pair) : active (swapP p) ↔ active p := by
  simp only [active,swapP,valid_swap,Prod.fst_swap,Prod.snd_swap,
    add_comm p.1.2 p.1.1,add_comm p.2.2 p.2.1]
  simp only [ne_eq,Prod.ext_iff,Prod.fst_swap,Prod.snd_swap]
  tauto

variable (s : Store) (w m : ℕ)

theorem digit_flip (p : Pair) (j : ℕ) (hj : j < w) :
    (decoded s w m).coeffAt (some (swapP p)) j =
      (decoded s w m).coeffAt (some p) (w+j) ∧
    (decoded s w m).coeffAt (some (swapP p)) (w+j) =
      (decoded s w m).coeffAt (some p) j := by
  simp only [Data.coeffAt,active_swap]
  split
  · simp [decoded,not_le.mpr hj,pos,swapP]
  · simp

theorem dot_flip (p q : Pair) :
    (decoded s w m).dot (some (swapP p)) (some (swapP q)) =
      (decoded s w m).dot (some p) (some q) := by
  have hs : (decoded s w m).size = w+w := two_mul w
  rw [Data.dot,Data.dot,hs,sum_range_add,sum_range_add]
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [(digit_flip s w m p j h).1,(digit_flip s w m p j h).2,
    (digit_flip s w m q j h).1,(digit_flip s w m q j h).2,add_comm]

theorem H_flip (p q : Pair) :
    (decoded s w m).H (some (swapP p)) (some (swapP q)) =
      (decoded s w m).H (some p) (some q) := by
  rw [Data.H,Data.H,dot_flip]
  have h : diff (some (swapP p)) = diff (some (swapP q)) ↔ diff (some p) = diff (some q) := by
    simp only [diff,swapP,Prod.fst_swap,Prod.snd_swap,Prod.mk.injEq,and_comm]
  simp only [h]

theorem C_flip (j a b : ℕ) (i k : Index) :
    (data j).C b a i.swap k.swap = (data j).C a b i k := by
  have h (s : Store) (w m : ℕ) : (decoded s w m).C b a i.swap k.swap =
      (decoded s w m).C a b i k :=
    H_flip s w m (i,k) (other a b k,other a b i)
  unfold data
  split <;> exact h _ _ _

end Strichartz.Free.Stability.Hermite.Squares
