module

public import Strichartz.SpectralNextSigns
import all Strichartz.SpectralNextSigns
public import Strichartz.SpectralNextEigenvector
import all Strichartz.SpectralNextEigenvector

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The Cartesian tensor indices and the polynomial multiindices agree
coordinate by coordinate, including total degree and factorial weight. -/
noncomputable section
open Finset MvPolynomial Real
namespace Strichartz.SpectralNextIdentification
abbrev Index := Free.Gauss.Line.Fock.Basis.SpectralNext.Index

def coordinates (n : Index) : Fin 4 → ℕ := ![n.1.1,n.1.2,n.2.1,n.2.2]
def indexFS (n : Index) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (coordinates n)
def fromFS (n : Fin 4 →₀ ℕ) : Index := ((n 0,n 1),(n 2,n 3))

@[simp] theorem indexFS_apply (n : Index) (i : Fin 4) : indexFS n i=coordinates n i := rfl

@[simp] theorem fromFS_indexFS (n : Index) : fromFS (indexFS n)=n := by
  rcases n with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rfl

@[simp] theorem indexFS_fromFS (n : Fin 4 →₀ ℕ) : indexFS (fromFS n)=n := by
  ext i
  fin_cases i <;> rfl

def indexEquiv : Index ≃ (Fin 4 →₀ ℕ) :=
  ⟨indexFS,fromFS,fromFS_indexFS,indexFS_fromFS⟩

theorem degree_indexFS (n : Index) : SpectralNextRadial.degree (indexFS n)=Free.Gauss.Line.Fock.Basis.SpectralNext.degree n := by
  simp [SpectralNextRadial.degree,Free.Gauss.Line.Fock.Basis.SpectralNext.degree,coordinates,Fin.sum_univ_succ]
  omega

def factorialWeight (n : Fin 4 →₀ ℕ) : ℝ := ∏ i : Fin 4,(n i).factorial

theorem factorialWeight_indexFS (n : Index) : factorialWeight (indexFS n)=
    (n.1.1.factorial:ℝ)*n.1.2.factorial*n.2.1.factorial*n.2.2.factorial := by
  simp [factorialWeight,coordinates,Fin.prod_univ_succ]
  ring

theorem factorialWeight_pos (n : Fin 4 →₀ ℕ) : 0<factorialWeight n := by
  apply prod_pos
  intro i hi
  exact Nat.cast_pos.mpr (Nat.factorial_pos _)

end Strichartz.SpectralNextIdentification
