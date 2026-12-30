module

public import Strichartz.Finite31FastDecode
import all Strichartz.Finite31FastDecode

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Finite31
open Gauss Squares Finset

def guardedDotCorrection (g : Squares.Data) (a b : ℕ) (i k : Index) : ℚ :=
  if active (i,k) ∧ active (other a b k,other a b i) then
    if diff (some (i,k))=diff (some (other a b k,other a b i)) then
      g.weight * (∑ t ∈ range g.size,
        g.coeff (some (i,k)) t * g.coeff (some (other a b k,other a b i)) t : ℤ)
    else 0
  else 0

theorem guardedDotCorrection_eq (g : Squares.Data) (a b : ℕ) (i k : Index) :
    guardedDotCorrection g a b i k = g.C a b i k := by
  rw [←FiniteNext.guardedCorrection_eq]
  unfold guardedDotCorrection FiniteNext.guardedCorrection
  split_ifs with h hd
  · simp only [Data.C,Data.H,hd,if_pos,Data.dot,Data.coeffAt,h.1,h.2]
  · simp only [Data.C,Data.H,hd,if_false]
  · rfl

def guardedDotMatrix (g : Squares.Data) (r : Row) (a b : ℕ) :
    RatTest.Mat (Representatives a b) :=
  Squares.kernel a b (fun i k => diag r a b i k - P a b i k - guardedDotCorrection g a b i k)

theorem guardedDotMatrix_eq (g : Squares.Data) (r : Row) (a b : ℕ) :
    guardedDotMatrix g r a b = g.matrix r a b := by
  simp only [guardedDotMatrix,guardedDotCorrection_eq,Data.matrix]

#print axioms guardedDotMatrix_eq
end Strichartz.Free.Stability.Hermite.Finite31
