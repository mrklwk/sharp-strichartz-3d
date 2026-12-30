module

public import Strichartz.SpectralNextIdentificationTwoMixed
import all Strichartz.SpectralNextIdentificationTwoMixed
public import Strichartz.SpectralNextIdentificationTwoProduct
import all Strichartz.SpectralNextIdentificationTwoProduct

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact scalar agreement of Gaussian contraction and Laplacian terms. -/
noncomputable section
open Finset MvPolynomial Real
open Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
open Strichartz.SpectralNextTwo
namespace Strichartz.SpectralNextIdentificationTwo

theorem scalar_shift_apply (v : Fin 2 → ℕ) (i : Fin 2) : shift v i=2*v i := by
  fin_cases i <;> simp [shift]

def functionFactorial (v : Fin 2 → ℕ) : ℝ := ∏ i : Fin 2,(v i).factorial

theorem functionFactorial_pos (v : Fin 2 → ℕ) : 0<functionFactorial v := by
  exact prod_pos (fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem multinomial_factorial (v : Fin 2 → ℕ) (k : ℕ) (hv : ∑ i,v i=k) :
    (Nat.multinomial univ v:ℝ)=(k.factorial:ℝ)/functionFactorial v := by
  apply (eq_div_iff (functionFactorial_pos v).ne').mpr
  have h := Nat.multinomial_spec univ v
  rw [hv] at h
  have hc : functionFactorial v*(Nat.multinomial univ v:ℝ)=k.factorial := by
    unfold functionFactorial
    exact_mod_cast h
  simpa only [mul_comm] using hc

theorem ascWeight_factorial (r : Fin 2 →₀ ℕ) (v : Fin 2 → ℕ) :
    ascWeight r v=factorialWeight (r+shift v)/factorialWeight r := by
  apply (eq_div_iff (factorialWeight_pos r).ne').mpr
  rw [mul_comm]
  simp only [factorialWeight,ascWeight,← prod_mul_distrib,Finsupp.add_apply,scalar_shift_apply]
  apply prod_congr rfl
  intro i hi
  exact_mod_cast Nat.factorial_mul_ascFactorial (r i) (2*v i)

theorem contraction_shift (q b : ℝ) (r : Fin 2 →₀ ℕ) (u v : Fin 2 → ℕ) :
    contractionTerm q b (r+shift u) (r+shift v) (fun i => r i)=
      q^SpectralNextTwo.degree r*b^(∑ i,u i)*b^(∑ i,v i)/
        (factorialWeight r*functionFactorial u*functionFactorial v) := by
  have hquad (j : ℕ) : realQuadratic b (2*j)=b^j/(j.factorial:ℝ) := by
    simp [realQuadratic]
  simp only [contractionTerm,Finsupp.add_apply,scalar_shift_apply,Nat.le_add_right,
    if_true,Nat.add_sub_cancel_left,hquad]
  simp only [prod_mul_distrib,prod_div_distrib,prod_pow_eq_pow_sum,factorialWeight,
    functionFactorial,SpectralNextTwo.degree]
  ring

theorem blockCoeff_contraction (q : ℝ) (d k : ℕ) :
    blockCoeff q (d+2*k) k=q^d*((1-q)/2)^(2*k)/(k.factorial:ℝ)^2 := by
  have ht : (2:ℝ)^(2*k)=4^k := by rw [pow_mul]; norm_num
  simp only [blockCoeff,SpectralNextRadial.blockCoeff,Nat.add_sub_cancel,div_pow,ht]
  ring

theorem scalar_coefficient_bridge (q : ℝ) (r : Fin 2 →₀ ℕ) (u v : Fin 2 → ℕ)
    (k : ℕ) (hu : ∑ i,u i=k) (hv : ∑ i,v i=k) :
    blockCoeff q (SpectralNextTwo.degree r+2*k) k*
        (Nat.multinomial univ u:ℝ)*(Nat.multinomial univ v:ℝ)*ascWeight r v=
      factorialWeight (r+shift v)*
        contractionTerm q ((1-q)/2) (r+shift u) (r+shift v) (fun i => r i) := by
  rw [blockCoeff_contraction,multinomial_factorial u k hu,multinomial_factorial v k hv,
    ascWeight_factorial,contraction_shift,hu,hv]
  have hk : (k.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hr := (factorialWeight_pos r).ne'
  have huf := (functionFactorial_pos u).ne'
  have hvf := (functionFactorial_pos v).ne'
  rw [show 2*k=k+k by omega,pow_add]
  field_simp

theorem scalar_coefficient_bridge_three_fifths (r : Fin 2 →₀ ℕ) (u v : Fin 2 → ℕ)
    (k : ℕ) (hu : ∑ i,u i=k) (hv : ∑ i,v i=k) :
    blockCoeff (3/5) (SpectralNextTwo.degree r+2*k) k*
        (Nat.multinomial univ u:ℝ)*(Nat.multinomial univ v:ℝ)*ascWeight r v=
      factorialWeight (r+shift v)*
        contractionTerm (3/5) (1/5) (r+shift u) (r+shift v) (fun i => r i) := by
  convert scalar_coefficient_bridge (3/5) r u v k hu hv using 1 <;> norm_num

end Strichartz.SpectralNextIdentificationTwo
