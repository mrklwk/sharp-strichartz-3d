module

public import Strichartz.HermiteBasis
import all Strichartz.HermiteBasis
public import Strichartz.GaussianPolynomialIntegral
import all Strichartz.GaussianPolynomialIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Weighted matrix entries for the actual standard line Hermite basis.
Every entry is an exact finite sum of Gaussian power moments. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

def standard : HilbertBasis ℕ ℂ LineH := h (a:=1) (by norm_num)

def realHermite (n : ℕ) : ℝ[X] :=
  ((hermite n).map (Int.castRingHom ℝ)).comp (C (√2)*X)

theorem realHermite_eval (n : ℕ) (x : ℝ) :
    (realHermite n).eval x = aeval (√2*x) (hermite n) := by
  simp [realHermite,Polynomial.eval_comp,Polynomial.eval_map,Polynomial.aeval_def]

theorem hermite_real_cast (n : ℕ) (y : ℝ) :
    aeval (y:ℂ) (hermite n) = (aeval y (hermite n):ℝ) := by
  exact aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) y (hermite n)

theorem standard_ae (n : ℕ) : ∀ᵐ x : ℝ ∂volume,
    standard n x = standard 0 x * (↑((realHermite n).eval x):ℂ) /
      (↑(√(n.factorial:ℝ)):ℂ) := by
  have he := hermite_basis (a:=1) (by norm_num) n
  simpa only [standard,head,scale,Complex.one_re,mul_one,← Complex.ofReal_mul,
    hermite_real_cast,realHermite_eval] using he

theorem standard_ground_density : ∀ᵐ x : ℝ ∂volume,
    ‖standard 0 x‖^2 = density x := by
  change ∀ᵐ x : ℝ ∂volume, ‖h (a:=1) (by norm_num) 0 x‖^2 = density x
  rw [head]
  filter_upwards [Lp.coeFn_smul (↑‖packet (a:=1) (by norm_num) 0‖:ℂ)⁻¹
    (packet (a:=1) (by norm_num) 0),packet_ae (a:=1) (by norm_num) 0] with x hx hy
  rw [unitPacket,hx,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,packet_sq,hy,kernel_sq]
  simp [mass,density,div_eq_mul_inv,mul_comm]

theorem standard_product (m n : ℕ) : ∀ᵐ x : ℝ ∂volume,
    conj (standard m x)*standard n x =
      (density x * ((realHermite m*realHermite n).eval x) /
        (√(m.factorial:ℝ)*√(n.factorial:ℝ)):ℝ) := by
  filter_upwards [standard_ae m,standard_ae n,standard_ground_density]
    with x hm hn hg
  rw [hm,hn,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  have he : conj (standard 0 x)*standard 0 x = (density x:ℂ) := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,hg]
  push_cast
  rw [Polynomial.eval_mul]
  push_cast
  linear_combination (↑((realHermite m).eval x)*↑((realHermite n).eval x)/
    (↑(√(m.factorial:ℝ))*↑(√(n.factorial:ℝ)))) * he

def matrixEntry (r : ℝ) (m n : ℕ) : ℂ :=
  ∫ x : ℝ, (exp (-r*x^2):ℂ)*conj (standard m x)*standard n x

theorem weighted_product (r : ℝ) (m n : ℕ) : ∀ᵐ x : ℝ ∂volume,
    (exp (-r*x^2):ℂ)*conj (standard m x)*standard n x =
      (((realHermite m*realHermite n).eval x * exp (-(1+r)*x^2)) /
        (√π*√(m.factorial:ℝ)*√(n.factorial:ℝ)):ℝ) := by
  filter_upwards [standard_product m n] with x hx
  rw [mul_assoc,hx,← Complex.ofReal_mul]
  congr 1
  rw [density]
  have he : exp (-r*x^2)*exp (-x^2) = exp (-(1+r)*x^2) := by
    rw [← exp_add]; congr 1; ring
  rw [← he]
  ring

theorem matrix_integrable {r : ℝ} (hr : -1 < r) (m n : ℕ) :
    Integrable (fun x : ℝ => (exp (-r*x^2):ℂ)*conj (standard m x)*standard n x) := by
  have hi := (spatial_polynomial_integrable (b:=1+r) (by linarith) (realHermite m*realHermite n)).div_const
    (√π*√(m.factorial:ℝ)*√(n.factorial:ℝ))
  exact hi.ofReal.congr (Filter.EventuallyEq.symm (weighted_product r m n))

theorem matrix_formula {r : ℝ} (hr : -1 < r) (m n : ℕ) :
    matrixEntry r m n = (polynomialMoment (1+r) (realHermite m*realHermite n) /
      (√π*√(m.factorial:ℝ)*√(n.factorial:ℝ)):ℝ) := by
  rw [matrixEntry,integral_congr_ae (weighted_product r m n),integral_complex_ofReal,
    integral_div,polynomial_integral (by linarith : 0 < 1+r)]

end Strichartz.Free.Gauss.Line.Fock.Basis
