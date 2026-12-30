module

public import Strichartz.HermiteMultiplierOperator
import all Strichartz.HermiteMultiplierOperator

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Actual polynomial weighted pairings for arbitrary L² inputs. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

theorem polynomial_inner_ae (P : ℝ[X]) (f g : LineH) :
    (fun x : ℝ => ⟪f x,polynomialAct P g x⟫_ℂ) =ᵐ[volume]
      (fun x => (↑(P.eval (coordinate x)):ℂ)*conj (f x)*g x) := by
  filter_upwards [polynomial_act_ae P g] with x hx
  rw [RCLike.inner_apply',hx]
  ring

theorem polynomial_inner_integrable (P : ℝ[X]) (f g : LineH) :
    Integrable (fun x : ℝ => (↑(P.eval (coordinate x)):ℂ)*conj (f x)*g x) :=
  (L2.integrable_inner (𝕜:=ℂ) f (polynomialAct P g)).congr (polynomial_inner_ae P f g)

theorem polynomial_inner_integral (P : ℝ[X]) (f g : LineH) :
    ⟪f,polynomialAct P g⟫_ℂ =
      ∫ x : ℝ, (↑(P.eval (coordinate x)):ℂ)*conj (f x)*g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (polynomial_inner_ae P f g)

theorem polynomial_pair_integrable (P : ℝ[X]) (f g : LineH) :
    Integrable (fun x : ℝ => P.eval (coordinate x)*⟪f x,g x⟫_ℝ) := by
  apply (L2.integrable_inner (𝕜:=ℝ) f (polynomialAct P g)).congr
  filter_upwards [polynomial_act_ae P g] with x hx
  rw [hx]
  change ⟪f x,(P.eval (coordinate x):ℝ) • g x⟫_ℝ = _
  simp [Complex.inner,Complex.mul_re]
  ring

theorem polynomial_pair_integral (P : ℝ[X]) (f g : LineH) :
    (∫ x : ℝ, P.eval (coordinate x)*⟪f x,g x⟫_ℝ) =
      ⟪f,polynomialAct P g⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [polynomial_act_ae P g] with x hx
  rw [hx]
  change _ = ⟪f x,(P.eval (coordinate x):ℝ) • g x⟫_ℝ
  simp [Complex.inner,Complex.mul_re]
  ring

theorem line_norm_sq_integral (f : LineH) :
    (∫ x : ℝ, ‖f x‖^2) = ‖f‖^2 := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ f,L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) f f)]
  simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.ofReal_re]

theorem line_real_pair_integral (f g : LineH) :
    (∫ x : ℝ, ⟪f x,g x⟫_ℝ) = (⟪f,g⟫_ℂ).re := by
  calc
    _ = ∫ x : ℝ, (⟪f x,g x⟫_ℂ).re := by
      apply integral_congr_ae
      filter_upwards with x
      simp [Complex.inner,Complex.mul_re]
    _ = (∫ x : ℝ, ⟪f x,g x⟫_ℂ).re :=
      Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜:=ℂ) f g)
    _ = _ := congrArg Complex.re (L2.inner_def (𝕜:=ℂ) f g).symm

end Strichartz.Free.Gauss.Line.Fock.Basis
