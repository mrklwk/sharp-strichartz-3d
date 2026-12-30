module

public import Strichartz.SpectralNextSigns
import all Strichartz.SpectralNextSigns
public import Strichartz.SpectralNextEigenvector
import all Strichartz.SpectralNextEigenvector

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Two-variable canonical polynomial block and the Cartesian index adapter. -/
noncomputable section
open Finset MvPolynomial Real
namespace Strichartz.SpectralNextTwo
abbrev Poly := MvPolynomial (Fin 2) ℝ
def radius : Poly := ∑ i : Fin 2,(X i)^2
def laplacian (p : Poly) : Poly := ∑ i : Fin 2,pderiv i (pderiv i p)
def degree (e : Fin 2 →₀ ℕ) : ℕ := ∑ i : Fin 2,e i
abbrev blockCoeff := SpectralNextRadial.blockCoeff
def gaussianBlock (q : ℝ) (N : ℕ) (p : Poly) : Poly :=
  ∑ k ∈ range (N/2+1),C (blockCoeff q N k)*radius^k*laplacian^[k] p
end Strichartz.SpectralNextTwo

namespace Strichartz.SpectralNextIdentificationTwo
abbrev Index := ℕ × ℕ

def coordinates (n : Index) : Fin 2 → ℕ := ![n.1,n.2]
def indexFS (n : Index) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (coordinates n)
def fromFS (n : Fin 2 →₀ ℕ) : Index := (n 0,n 1)
def pairDegree (n : Index) : ℕ := n.1+n.2
def positivePair (n m : Index) : ℝ :=
  Free.Gauss.Line.Fock.Basis.SpectralNext.positiveLine n.1 m.1*
    Free.Gauss.Line.Fock.Basis.SpectralNext.positiveLine n.2 m.2

@[simp] theorem indexFS_apply (n : Index) (i : Fin 2) : indexFS n i=coordinates n i := rfl
@[simp] theorem fromFS_indexFS (n : Index) : fromFS (indexFS n)=n := by
  rcases n with ⟨a,b⟩
  rfl
@[simp] theorem indexFS_fromFS (n : Fin 2 →₀ ℕ) : indexFS (fromFS n)=n := by
  ext i
  fin_cases i <;> rfl

def indexEquiv : Index ≃ (Fin 2 →₀ ℕ) :=
  ⟨indexFS,fromFS,fromFS_indexFS,indexFS_fromFS⟩

theorem degree_indexFS (n : Index) : SpectralNextTwo.degree (indexFS n)=pairDegree n := by
  simp [SpectralNextTwo.degree,pairDegree,coordinates,Fin.sum_univ_succ]

def factorialWeight (n : Fin 2 →₀ ℕ) : ℝ := ∏ i : Fin 2,(n i).factorial

theorem factorialWeight_indexFS (n : Index) : factorialWeight (indexFS n)=
    (n.1.factorial:ℝ)*n.2.factorial := by
  simp [factorialWeight,coordinates,Fin.prod_univ_succ]

theorem factorialWeight_pos (n : Fin 2 →₀ ℕ) : 0<factorialWeight n := by
  apply prod_pos
  intro i hi
  exact Nat.cast_pos.mpr (Nat.factorial_pos _)
end Strichartz.SpectralNextIdentificationTwo
