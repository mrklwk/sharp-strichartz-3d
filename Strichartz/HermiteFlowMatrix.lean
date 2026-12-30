module

public import Strichartz.HermiteFlowFormula
import all Strichartz.HermiteFlowFormula
public import Strichartz.HermitePolynomialKernel
import all Strichartz.HermitePolynomialKernel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact moving-coordinate multiplier entries for the free evolution. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ) (t : ℝ)

def movingWeight (P : ℝ[X]) (a c : ℂ) (t x : ℝ) : ℝ :=
  P.eval (coordinate (nu a t * (x-center a c t)))

theorem flow_polynomial_product (P : ℝ[X]) (m n : ℕ) : ∀ᵐ x : ℝ ∂volume,
    (↑(movingWeight P a c t x):ℂ) * conj (lineFlow t (shifted ha c m) x) *
      lineFlow t (shifted ha c n) x =
    (conj (modePhase a t)^m * modePhase a t^n) * (nu a t:ℂ) *
      polynomialKernel P m n (nu a t * (x-center a c t)) := by
  filter_upwards [shifted_flow_hermite ha c t m,shifted_flow_hermite ha c t n,
    flow_ground_sq ha c t] with x hm hn hg
  have he : conj (lineFlow t (shift ha c 0) x) * lineFlow t (shift ha c 0) x =
      (nu a t * density (nu a t * (x-center a c t)):ℝ) := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,hg]
    congr 1
    simp only [density,mul_pow]
    ring
  rw [hm,hn,map_div₀,map_mul,map_mul,map_pow,Complex.conj_ofReal,Complex.conj_ofReal]
  simp only [movingWeight,polynomialKernel,Polynomial.eval_mul]
  push_cast at he ⊢
  linear_combination (↑(P.eval (coordinate (nu a t*(x-center a c t)))) *
    conj (modePhase a t)^m * modePhase a t^n *
    ↑((realHermite m).eval (nu a t*(x-center a c t))) *
    ↑((realHermite n).eval (nu a t*(x-center a c t))) /
    (↑√(m.factorial:ℝ)*↑√(n.factorial:ℝ))) * he

theorem flow_polynomial_integrable (P : ℝ[X]) (m n : ℕ) :
    Integrable (fun x : ℝ => (↑(movingWeight P a c t x):ℂ) *
      conj (lineFlow t (shifted ha c m) x) * lineFlow t (shifted ha c n) x) := by
  have hi := ((polynomial_kernel_integrable P m n).comp_mul_left'
    (nu_pos ha t).ne').comp_sub_right (center a c t)
  exact (hi.const_mul ((conj (modePhase a t)^m*modePhase a t^n)*(nu a t:ℂ))).congr
    (Filter.EventuallyEq.symm (flow_polynomial_product ha c t P m n))

theorem flow_polynomial_entry (P : ℝ[X]) (m n : ℕ) :
    (∫ x : ℝ, (↑(movingWeight P a c t x):ℂ) *
      conj (lineFlow t (shifted ha c m) x) * lineFlow t (shifted ha c n) x) =
    (conj (modePhase a t)^m*modePhase a t^n)*polynomialMatrix P m n := by
  rw [integral_congr_ae (flow_polynomial_product ha c t P m n)]
  erw [integral_const_mul,
    integral_sub_right_eq_self (fun x => polynomialKernel P m n (nu a t*x)),
    Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (nu_pos ha t)),
    polynomial_kernel_integral,Complex.real_smul,Complex.ofReal_inv]
  have hn : (↑(nu a t):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (nu_pos ha t).ne'
  field_simp

end Strichartz.Free.Gauss.Line.Fock.Basis
