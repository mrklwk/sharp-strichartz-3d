module

public import Strichartz.SpectralNextIdentificationTwoMixed
import all Strichartz.SpectralNextIdentificationTwoMixed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A complete finite coefficient expansion of the canonical Gaussian
block, in two coordinate-multinomial indices. -/
noncomputable section
open Finset MvPolynomial
open scoped Function
namespace Strichartz.SpectralNextIdentificationTwo
open SpectralNextTwo
set_option maxHeartbeats 2000000

theorem shift_apply (v : Fin 2 → ℕ) (i : Fin 2) : shift v i=2*v i := by
  fin_cases i <;> simp [shift]

theorem radius_product (v : Fin 2 → ℕ) :
    (∏ i : Fin 2,((X i:Poly)^2)^v i)=monomial (shift v) 1 := by
  simp_rw [←pow_mul]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,X_pow_eq_monomial,monomial_mul,one_mul,mul_one]
  rfl

theorem radius_multinomial (k : ℕ) :
    radius^k=∑ u ∈ piAntidiag (univ : Finset (Fin 2)) k,
      monomial (shift u) (Nat.multinomial univ u:ℝ) := by
  have hc : (↑(univ : Finset (Fin 2)) : Set (Fin 2)).Pairwise
      (Commute on (fun i => (X i:Poly)^2)) := by
    intro i hi j hj hij
    exact Commute.all _ _
  rw [radius,Finset.sum_pow_eq_sum_piAntidiag_of_commute _ _ hc]
  apply sum_congr rfl
  intro u hu
  rw [Finset.noncommProd_eq_prod,radius_product,←map_natCast C (Nat.multinomial univ u),
    C_mul_monomial,mul_one]

def canonicalCoefficient (q : ℝ) (N : ℕ) (n m : Fin 2 →₀ ℕ) : ℝ :=
  ∑ k ∈ range (N/2+1),blockCoeff q N k*
    ∑ u ∈ piAntidiag (univ : Finset (Fin 2)) k,
      if shift u≤n then (Nat.multinomial univ u:ℝ)*
        ∑ v ∈ piAntidiag (univ : Finset (Fin 2)) k,
          (Nat.multinomial univ v:ℝ)*ascWeight (n-shift u) v*
            (if m=n-shift u+shift v then 1 else 0)
      else 0

theorem coeff_gaussianBlock (q : ℝ) (N : ℕ) (n m : Fin 2 →₀ ℕ) :
    ((gaussianBlock q N (monomial m 1))).coeff n=canonicalCoefficient q N n m := by
  classical
  unfold gaussianBlock canonicalCoefficient
  rw [coeff_sum]
  apply sum_congr rfl
  intro k hk
  rw [mul_assoc,coeff_C_mul]
  congr 1
  rw [radius_multinomial,sum_mul,coeff_sum]
  apply sum_congr rfl
  intro u hu
  rw [coeff_monomial_mul']
  split_ifs with h
  · rw [coeff_laplacian_power]
    simp only [coeff_monomial,eq_comm]
  · rfl

end Strichartz.SpectralNextIdentificationTwo
