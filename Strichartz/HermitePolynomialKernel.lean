module

public import Strichartz.HermitePolynomialMultiplier
import all Strichartz.HermitePolynomialMultiplier
public import Strichartz.HermiteFlowPhase
import all Strichartz.HermiteFlowPhase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A continuous scalar kernel for the polynomial multiplier, and its
parity. Opposite-parity Hermite modes have exactly zero matrix entry. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

def polynomialKernel (P : ℝ[X]) (m n : ℕ) (x : ℝ) : ℂ :=
  (P.eval (coordinate x) * density x * (realHermite m*realHermite n).eval x /
    (√(m.factorial:ℝ)*√(n.factorial:ℝ)):ℝ)

theorem polynomial_kernel_ae (P : ℝ[X]) (m n : ℕ) : ∀ᵐ x : ℝ ∂volume,
    (↑(P.eval (coordinate x)):ℂ)*conj (standard m x)*standard n x =
      polynomialKernel P m n x := by
  filter_upwards [standard_product m n] with x hx
  rw [mul_assoc,hx,polynomialKernel]
  push_cast
  ring

theorem polynomial_kernel_integrable (P : ℝ[X]) (m n : ℕ) :
    Integrable (polynomialKernel P m n) :=
  (polynomial_matrix_integrable P m n).congr (polynomial_kernel_ae P m n)

theorem polynomial_kernel_integral (P : ℝ[X]) (m n : ℕ) :
    (∫ x, polynomialKernel P m n x) = polynomialMatrix P m n :=
  integral_congr_ae (Filter.EventuallyEq.symm (polynomial_kernel_ae P m n))

theorem hermite_neg_argument (u : ℂ) (n : ℕ) :
    aeval (-u) (hermite n) = (-1:ℂ)^n * aeval u (hermite n) := by
  have hf : HasFPowerSeriesAt (wave (-u)) (scaledWaveSeries u (-1)) 0 := by
    convert scaled_wave_analytic u (-1) using 1
    funext z
    unfold wave
    congr 1
    ring
  have he := congrArg (fun S : FormalMultilinearSeries ℂ ℂ ℂ => S.coeff n)
    ((wave_analytic (-u)).eq_formalMultilinearSeries hf)
  rw [wave_coefficient,scaled_wave_coefficient] at he
  have hn : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp at he
  exact he

theorem realHermite_neg (n : ℕ) (x : ℝ) :
    (realHermite n).eval (-x) = (-1:ℝ)^n * (realHermite n).eval x := by
  have he := hermite_neg_argument (↑(√2*x):ℂ) n
  rw [← Complex.ofReal_neg,hermite_real_cast,hermite_real_cast] at he
  simp only [realHermite_eval,mul_neg]
  exact_mod_cast he

theorem polynomial_kernel_neg (P : ℝ[X]) (m n : ℕ) (x : ℝ) :
    polynomialKernel P m n (-x) = (-1:ℂ)^(m+n)*polynomialKernel P m n x := by
  simp only [polynomialKernel,Polynomial.eval_mul,realHermite_neg,coordinate,density,neg_sq]
  push_cast
  rw [pow_add]
  ring

theorem polynomial_matrix_parity (P : ℝ[X]) (m n : ℕ) (h : m%2 ≠ n%2) :
    polynomialMatrix P m n = 0 := by
  have ho : Odd (m+n) := Nat.odd_iff.mpr (by omega)
  have he := integral_neg_eq_self (polynomialKernel P m n) volume
  simp_rw [polynomial_kernel_neg,ho.neg_one_pow] at he
  simp only [neg_one_mul,integral_neg] at he
  rw [polynomial_kernel_integral] at he
  linear_combination -he / 2

end Strichartz.Free.Gauss.Line.Fock.Basis
