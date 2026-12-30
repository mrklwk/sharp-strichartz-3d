module

public import Strichartz.Finite31GramEntries
import all Strichartz.Finite31GramEntries

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Balanced storage for candidate integers. Correctness is established by
the entry and elimination certificates, independently of the generator. -/
namespace Strichartz.Bareiss.Finite31
inductive IntegerTable where
  | empty
  | node (key : ℕ) (value : ℤ) (lower upper : IntegerTable)

def IntegerTable.get : IntegerTable → ℕ → ℤ
  | .empty, _ => 0
  | .node k v l r, i => if i=k then v else if i < k then l.get i else r.get i

def triangular (n p : ℕ) (v : IntegerTable) : ZMat (Fin n) :=
  fun i j => if p ≤ min i.val j.val then
    v.get (n*max i.val j.val+min i.val j.val) else 0

theorem triangular_symm (n p : ℕ) (v : IntegerTable) (i j : Fin n) :
    triangular n p v i j = triangular n p v j i := by
  simp only [triangular,min_comm,max_comm]

theorem triangular_zero (n p : ℕ) (v : IntegerTable) (i j : Fin n)
    (hi : i.val < p) : triangular n p v i j=0 := by
  simp only [triangular,if_neg (show ¬p ≤ min i.val j.val by omega)]

theorem step_integer_tables {n : ℕ} (p : Fin n) (v w : IntegerTable) (d : ℤ)
    (hp : 0 < triangular n p.val v p p) (hd : d ≠ 0)
    (h : TailStep (triangular n p.val v) (triangular n (p.val+1) w) p d) :
    FiniteNext.Step (triangular n p.val v) (triangular n (p.val+1) w) p d :=
  step_of_tail hp hd (triangular_symm n p.val v)
    (triangular_symm n (p.val+1) w)
    (fun i j hi => triangular_zero n p.val v i j hi)
    (fun i j hi => triangular_zero n (p.val+1) w i j (by omega)) h

#print axioms step_integer_tables
end Strichartz.Bareiss.Finite31
