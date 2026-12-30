module

public import Strichartz.SliceFluxField
import all Strichartz.SliceFluxField

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Differentiating the current. At a zero of the entire function the
current vanishes locally. Everywhere else the logarithmic derivative
has a complex derivative, which will drop out of the divergence. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Slice
open Projection.Model

variable {A : ℂ → ℂ} {χ : ℝ → ℝ} {a : ℝ}

theorem score_deriv (ha : Differentiable ℂ A) {z : ℂ} (hz : A z ≠ 0) (v : ℂ) :
    fderiv ℝ (score A) z v = v*deriv (deriv A / A) z - conj v := by
  have hd : DifferentiableAt ℂ (deriv A) z := (ha.analyticAt z).deriv.differentiableAt
  have h : HasFDerivAt (score A) _ z :=
    (realDeriv (hd.div (ha z) hz)).sub Complex.conjCLE.hasFDerivAt
  rw [h.fderiv,_root_.sub_apply,span_real]
  rfl

theorem current_deriv (ha : Differentiable ℂ A) (hc : ContDiff ℝ 1 χ)
    (hp : 0 < a) (h₀ : ∀ x, x ≤ a → χ x = 0) (z v : ℂ) :
    fderiv ℝ (current A χ) z v =
      χ (overlap A z) • (v*deriv (deriv A / A) z - conj v) +
        (deriv χ (overlap A z) * (2*overlap A z*(score A z*v).re)) • score A z := by
  by_cases hz : A z = 0
  · have ho : overlap A z = 0 := by simp [overlap,hz]
    rw [(current_local ha hp h₀ hz).fderiv_eq,fderiv_const,ho,h₀ 0 hp.le]
    simp [Complex.real_smul]
  have h₁ := ((hc.comp (smooth_overlap ha)).differentiable one_ne_zero z).hasFDerivAt
  have h₂ := ((score_diff ha hz).differentiableAt one_ne_zero).hasFDerivAt
  have h : HasFDerivAt (current A χ) _ z := h₁.smul h₂
  rw [h.fderiv,_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,score_deriv ha hz]
  exact congrArg (fun t : ℝ => χ (overlap A z) • (v*deriv (deriv A / A) z - conj v) +
    t • score A z) (chain ha hc z v)

theorem divergence_identity (s d : ℂ) (c l u : ℝ) :
    let j := fun v : ℂ => c • (v*d - conj v) + (l * (2*u*(s*v).re)) • s
    (j 1 + Complex.I*j Complex.I).re = 2*(l*u*‖s‖^2-c) := by
  dsimp only
  simp only [Complex.real_smul,Complex.add_re,Complex.mul_re,Complex.sub_re,
    Complex.conj_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im,Complex.add_im,Complex.mul_im,Complex.sub_im,Complex.conj_im,
    Complex.sq_norm,Complex.normSq_apply]
  ring

end Strichartz.Slice
