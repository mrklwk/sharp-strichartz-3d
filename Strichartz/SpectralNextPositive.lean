module

public import Strichartz.SpectralNextEigenvector
import all Strichartz.SpectralNextEigenvector
public import Mathlib.Algebra.MvPolynomial.Coeff
import all Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Monad
import all Mathlib.Algebra.MvPolynomial.Monad

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Strictly positive coefficients of the explicit radial eigenvector
on every index in its coordinate-parity and total-degree class. -/
noncomputable section
open Finset MvPolynomial
namespace Strichartz.SpectralNextRadial

def squareVariables : Poly →ₐ[ℝ] Poly := bind₁ fun i => X i^2

theorem squareVariables_X (i : Fin 4) : squareVariables (X i)=X i^2 :=
  eval₂Hom_X' _ _ _

theorem squareVariables_monomial (d : Fin 4 →₀ ℕ) (r : ℝ) :
    squareVariables (monomial d r)=monomial (2 • d) r := by
  rw [squareVariables,bind₁_monomial,monomial_eq,
    Finsupp.prod_of_support_subset _ Finsupp.support_smul]
  · simp [pow_mul]
  · simp

theorem coeff_squareVariables (p : Poly) (m : Fin 4 →₀ ℕ) :
    (squareVariables p).coeff (2 • m)=p.coeff m := by
  classical
  induction p using MvPolynomial.induction_on' <;>
    simp [*,squareVariables_monomial,nsmul_right_inj (by decide : (2:ℕ)≠0)]

theorem expanded_radius :
    squareVariables (∑ i : Fin 4,(X i:Poly))=radius := by
  simp [radius,map_sum,squareVariables_X]

theorem radial_coefficient (a : ℕ) (e k : Fin 4 →₀ ℕ) :
    (radial a e).coeff (2 • k+e)=
      if degree k=a then (k.multinomial:ℝ) else 0 := by
  rw [radial,coeff_mul_monomial,mul_one,← expanded_radius,← map_pow,
    coeff_squareVariables,coeff_sum_X_pow_of_fintype]
  rw [Finsupp.sum_of_support_subset _ (subset_univ _) _ (by simp)]
  simp only [degree,Nat.cast_ite,Nat.cast_zero]

theorem radial_coefficient_pos (a : ℕ) (e k : Fin 4 →₀ ℕ) (hk : degree k=a) :
    0<(radial a e).coeff (2 • k+e) := by
  rw [radial_coefficient,if_pos hk]
  exact_mod_cast Nat.multinomial_pos k.support k

theorem positive_radial_eigenvector (q : ℝ) (a : ℕ) (e : Fin 4 →₀ ℕ)
    (he : ∀ i,e i≤1) :
    gaussianBlock q (2*a+degree e) (radial a e)=
        C (BinomialEnergy.fourEigenvalue q a (degree e))*radial a e ∧
      ∀ k : Fin 4 →₀ ℕ,degree k=a → 0<(radial a e).coeff (2 • k+e) :=
  ⟨gaussianBlock_radial q a e he,radial_coefficient_pos a e⟩

end Strichartz.SpectralNextRadial
