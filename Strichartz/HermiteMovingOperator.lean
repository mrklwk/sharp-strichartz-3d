module

public import Strichartz.HermiteTimeDiagonal
import all Strichartz.HermiteTimeDiagonal
public import Strichartz.HermiteMultiplierOperator
import all Strichartz.HermiteMultiplierOperator

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Bounded moving multipliers on the actual line L² space. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

def movingPolynomialWeight (P : ℝ[X]) (a c : ℂ) (t : ℝ) : Smooth.Weight ℝ where
  val x := movingWeight P a c t x / polynomialBound P
  meas := by unfold movingWeight coordinate; fun_prop
  bound x := by
    rw [abs_div,abs_of_pos (polynomialBound_pos P)]
    exact (div_le_one (polynomialBound_pos P)).mpr
      (polynomial_bound P (coordinate_pos _).le (coordinate_le_one _))

def movingPolynomialAct (P : ℝ[X]) (a c : ℂ) (t : ℝ) : LineH →L[ℂ] LineH :=
  (polynomialBound P:ℂ) • (movingPolynomialWeight P a c t).act volume

theorem moving_polynomial_act_ae (P : ℝ[X]) (a c : ℂ) (t : ℝ) (f : LineH) :
    ⇑(movingPolynomialAct P a c t f) =ᵐ[volume]
      fun x => (↑(movingWeight P a c t x):ℂ)*f x := by
  have hn : (polynomialBound P:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (polynomialBound_pos P).ne'
  filter_upwards [Lp.coeFn_smul (polynomialBound P:ℂ) ((movingPolynomialWeight P a c t).act volume f),
    (movingPolynomialWeight P a c t).act_ae f] with x hs hw
  change ((polynomialBound P:ℂ) • (movingPolynomialWeight P a c t).act volume f) x = _
  rw [hs,Pi.smul_apply,smul_eq_mul,hw]
  change (polynomialBound P:ℂ)*((↑(movingWeight P a c t x/polynomialBound P):ℂ)*f x) = _
  push_cast
  field_simp

theorem moving_polynomial_act_bound (P : ℝ[X]) (a c : ℂ) (t : ℝ) (f : LineH) :
    ‖movingPolynomialAct P a c t f‖ ≤ polynomialBound P*‖f‖ := by
  change ‖(polynomialBound P:ℂ) • (movingPolynomialWeight P a c t).act volume f‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (polynomialBound_pos P).le]
  exact mul_le_mul_of_nonneg_left ((movingPolynomialWeight P a c t).act_le f)
    (polynomialBound_pos P).le

def evolvedForm (P : ℝ[X]) (a c : ℂ) (t : ℝ) (f g : LineH) : ℂ :=
  ⟪lineFlow t f,movingPolynomialAct P a c t (lineFlow t g)⟫_ℂ

theorem evolved_form_integral (P : ℝ[X]) (a c : ℂ) (t : ℝ) (f g : LineH) :
    evolvedForm P a c t f g =
      ∫ x : ℝ, (↑(movingWeight P a c t x):ℂ)*conj (lineFlow t f x)*lineFlow t g x := by
  rw [evolvedForm,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [moving_polynomial_act_ae P a c t (lineFlow t g)] with x hx
  rw [RCLike.inner_apply',hx]
  ring

theorem evolved_form_bound (P : ℝ[X]) (a c : ℂ) (t : ℝ) (f g : LineH) :
    ‖evolvedForm P a c t f g‖ ≤ polynomialBound P*‖f‖*‖g‖ := by
  unfold evolvedForm
  calc
    _ ≤ ‖lineFlow t f‖ * ‖movingPolynomialAct P a c t (lineFlow t g)‖ := norm_inner_le_norm _ _
    _ ≤ ‖lineFlow t f‖ * (polynomialBound P*‖lineFlow t g‖) :=
      mul_le_mul_of_nonneg_left (moving_polynomial_act_bound P a c t _) (norm_nonneg _)
    _ = _ := by rw [lineFlow_norm,lineFlow_norm]; ring

theorem evolved_form_continuous (P : ℝ[X]) (a c : ℂ) (t : ℝ) :
    Continuous (fun v : LineH × LineH => evolvedForm P a c t v.1 v.2) := by
  change Continuous (fun v : LineH × LineH =>
    ⟪DimFlow.evolve t v.1,movingPolynomialAct P a c t (DimFlow.evolve t v.2)⟫_ℂ)
  fun_prop

theorem evolved_form_entry {a : ℂ} (ha : 0 < a.re) (c : ℂ) (P : ℝ[X]) (t : ℝ) (m n : ℕ) :
    evolvedForm P a c t (shifted ha c m) (shifted ha c n) =
      (conj (modePhase a t)^m*modePhase a t^n)*polynomialMatrix P m n := by
  rw [evolved_form_integral,flow_polynomial_entry ha c t P m n]

end Strichartz.Free.Gauss.Line.Fock.Basis
