module

public import Strichartz.HermiteQuadraticForm
import all Strichartz.HermiteQuadraticForm
public import Strichartz.SmoothPlaneCut
import all Strichartz.SmoothPlaneCut

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The polynomial matrix is the matrix of a bounded multiplication
operator on the actual L² space. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

def polynomialBound (P : ℝ[X]) : ℝ := 1+∑ k ∈ range (P.natDegree+1), |P.coeff k|

theorem polynomialBound_pos (P : ℝ[X]) : 0 < polynomialBound P := by
  unfold polynomialBound
  positivity

theorem polynomial_bound (P : ℝ[X]) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    |P.eval v| ≤ polynomialBound P := by
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ k ∈ range (P.natDegree+1), |P.coeff k*v^k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (P.natDegree+1), |P.coeff k| := by
      apply sum_le_sum
      intro k hk
      rw [abs_mul,abs_of_nonneg (pow_nonneg hv k)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hv hv' (n:=k))
    _ ≤ _ := by unfold polynomialBound; linarith

def polynomialWeight (P : ℝ[X]) : Smooth.Weight ℝ where
  val x := P.eval (coordinate x)/polynomialBound P
  meas := by unfold coordinate; fun_prop
  bound x := by
    rw [abs_div,abs_of_pos (polynomialBound_pos P)]
    exact (div_le_one (polynomialBound_pos P)).mpr
      (polynomial_bound P (coordinate_pos x).le (coordinate_le_one x))

def polynomialAct (P : ℝ[X]) : LineH →L[ℂ] LineH :=
  (polynomialBound P:ℂ) • (polynomialWeight P).act volume

theorem polynomial_act_ae (P : ℝ[X]) (f : LineH) :
    ⇑(polynomialAct P f) =ᵐ[volume] fun x => (↑(P.eval (coordinate x)):ℂ)*f x := by
  have hn : (polynomialBound P:ℂ) ≠ 0 := by
    exact_mod_cast (polynomialBound_pos P).ne'
  filter_upwards [Lp.coeFn_smul (polynomialBound P:ℂ) ((polynomialWeight P).act volume f),
    (polynomialWeight P).act_ae f] with x hs hw
  change ((polynomialBound P:ℂ) • (polynomialWeight P).act volume f) x = _
  rw [hs,Pi.smul_apply,smul_eq_mul,hw]
  change (polynomialBound P:ℂ)*((↑(P.eval (coordinate x)/polynomialBound P):ℂ)*f x) = _
  push_cast
  field_simp

theorem polynomial_act_entry (P : ℝ[X]) (m n : ℕ) :
    ⟪standard m,polynomialAct P (standard n)⟫_ℂ = polynomialMatrix P m n := by
  rw [L2.inner_def,polynomialMatrix]
  apply integral_congr_ae
  filter_upwards [polynomial_act_ae P (standard n)] with x hx
  rw [RCLike.inner_apply',hx]
  ring

theorem polynomial_act_quadratic (P : ℝ[X]) (f : LineH) :
    ⟪f,polynomialAct P f⟫_ℂ =
      (↑(∫ x : ℝ, P.eval (coordinate x)*‖f x‖^2):ℂ) := by
  rw [L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [polynomial_act_ae P f] with x hx
  rw [RCLike.inner_apply',hx,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul']
  ring

theorem polynomial_act_integrable (P : ℝ[X]) (f : LineH) :
    Integrable (fun x : ℝ => P.eval (coordinate x)*‖f x‖^2) := by
  have hi := (L2.integrable_inner (𝕜:=ℂ) f (polynomialAct P f)).re
  apply hi.congr
  filter_upwards [polynomial_act_ae P f] with x hx
  have he : ⟪f x,polynomialAct P f x⟫_ℂ =
      (↑(P.eval (coordinate x)*‖f x‖^2):ℂ) := by
    rw [RCLike.inner_apply',hx,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul']
    ring
  exact congrArg Complex.re he

end Strichartz.Free.Gauss.Line.Fock.Basis
