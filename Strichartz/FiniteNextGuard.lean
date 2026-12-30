module

public import Strichartz.TinyLow
import all Strichartz.TinyLow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Zero guards for the correction remove products with an inactive
factor before decoding any packed coefficient. -/
namespace Strichartz.Free.Stability.Hermite.FiniteNext
open Gauss Squares

def guardedCorrection (g : Squares.Data) (a b : ℕ) (i k : Index) : ℚ :=
  if active (i,k) ∧ active (other a b k,other a b i) then g.C a b i k else 0

theorem guardedCorrection_eq (g : Squares.Data) (a b : ℕ) (i k : Index) :
    guardedCorrection g a b i k = g.C a b i k := by
  unfold guardedCorrection
  split
  · rfl
  · next h =>
    unfold Squares.Data.C
    by_cases hp : active (i,k)
    · have hq : ¬active (other a b k,other a b i) := fun hq => h ⟨hp,hq⟩
      rw [g.symm,g.zero hq]
    · rw [g.zero hp]

def guardedMatrix (g : Squares.Data) (r : Row) (a b : ℕ) :
    RatTest.Mat (Representatives a b) :=
  Squares.kernel a b (fun i k => Squares.diag r a b i k - Squares.P a b i k - guardedCorrection g a b i k)

theorem guardedMatrix_eq (g : Squares.Data) (r : Row) (a b : ℕ) :
    guardedMatrix g r a b = g.matrix r a b := by
  simp only [guardedMatrix,guardedCorrection_eq,Squares.Data.matrix]

end Strichartz.Free.Stability.Hermite.FiniteNext
