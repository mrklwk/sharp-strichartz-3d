module

public import Strichartz.HermitePolynomialPair
import all Strichartz.HermitePolynomialPair
public import Strichartz.HermiteMovingOperator
import all Strichartz.HermiteMovingOperator

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory Real Polynomial
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

theorem polynomial_real_pair_complex (P : ℝ[X]) (f g : LineH) :
    (∫ x : ℝ, P.eval (coordinate x)*⟪f x,g x⟫_ℝ) =
      (⟪f,polynomialAct P g⟫_ℂ).re := by
  calc
    _ = ∫ x : ℝ, ((↑(P.eval (coordinate x)):ℂ)*conj (f x)*g x).re := by
      apply integral_congr_ae
      filter_upwards with x
      simp [Complex.inner,Complex.mul_re]
      ring
    _ = (∫ x : ℝ, (↑(P.eval (coordinate x)):ℂ)*conj (f x)*g x).re :=
      Complex.reCLM.integral_comp_comm (polynomial_inner_integrable P f g)
    _ = _ := congrArg Complex.re (polynomial_inner_integral P f g).symm

theorem moving_inner_integrable (P : ℝ[X]) (a c : ℂ) (t : ℝ) (f g : LineH) :
    Integrable (fun x : ℝ => (↑(movingWeight P a c t x):ℂ)*
      conj (lineFlow t f x)*lineFlow t g x) := by
  apply (L2.integrable_inner (𝕜:=ℂ) (lineFlow t f)
    (movingPolynomialAct P a c t (lineFlow t g))).congr
  filter_upwards [moving_polynomial_act_ae P a c t (lineFlow t g)] with x hx
  rw [RCLike.inner_apply',hx]
  ring

theorem evolved_form_real_integral (P : ℝ[X]) (a c : ℂ) (t : ℝ) (f g : LineH) :
    (evolvedForm P a c t f g).re =
      ∫ x : ℝ, movingWeight P a c t x*⟪lineFlow t f x,lineFlow t g x⟫_ℝ := by
  rw [evolved_form_integral]
  have h := Complex.reCLM.integral_comp_comm (moving_inner_integrable P a c t f g)
  change (∫ x : ℝ, ((↑(movingWeight P a c t x):ℂ)*
    conj (lineFlow t f x)*lineFlow t g x).re) =
      (∫ x : ℝ, (↑(movingWeight P a c t x):ℂ)*
        conj (lineFlow t f x)*lineFlow t g x).re at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  simp [Complex.inner,Complex.mul_re]
  ring

end Strichartz.Free.Gauss.Line.Fock.Basis
