module

public import Strichartz.SpectralNextIdentificationIndex
import all Strichartz.SpectralNextIdentificationIndex

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact coefficients and commutation of the polynomial derivatives. -/
noncomputable section
open Finset MvPolynomial
namespace Strichartz.SpectralNextIdentification
open SpectralNextRadial
set_option maxHeartbeats 1000000

theorem coeff_X_pderiv (i : Fin 4) (n : Fin 4 →₀ ℕ) (p : Poly) :
    (X i*pderiv i p).coeff n=(n i:ℝ)*p.coeff n := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [X_mul_pderiv_monomial,nsmul_eq_mul,←map_natCast C (m i),coeff_C_mul]
    simp only [coeff_monomial]
    split_ifs with h
    · subst m
      rfl
    · simp
  | add p q hp hq =>
    simp only [map_add,mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq]

theorem coeff_pderiv (i : Fin 4) (n : Fin 4 →₀ ℕ) (p : Poly) :
    (pderiv i p).coeff n=((n i:ℝ)+1)*p.coeff (n+Finsupp.single i 1) := by
  simpa only [mul_comm] using MvPolynomial.coeff_pderiv (i := i) p n

theorem partials_commute (i j : Fin 4) (p : Poly) :
    pderiv i (pderiv j p)=pderiv j (pderiv i p) := by
  exact MvPolynomial.pderiv_comm i j p

def D (i : Fin 4) : Module.End ℝ Poly := (pderiv i).toLinearMap

theorem D_commute (i j : Fin 4) : Commute (D i) (D j) := by
  apply LinearMap.ext
  intro p
  exact partials_commute i j p

theorem coeff_iterated_partial (i : Fin 4) (k : ℕ) (n : Fin 4 →₀ ℕ) (p : Poly) :
    ((pderiv i)^[k] p).coeff n=((n i+1).ascFactorial k:ℝ)*p.coeff (n+Finsupp.single i k) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,ih,coeff_pderiv]
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.ascFactorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one,Finsupp.single_add]
    simp only [add_assoc]
    ring

end Strichartz.SpectralNextIdentification
