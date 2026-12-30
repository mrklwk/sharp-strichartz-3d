module

public import Strichartz.LineFockCompact
import all Strichartz.LineFockCompact
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import all Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import all Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The total divergence of a compactly supported C¹ field is zero,
written in complex coordinates. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Slice
variable {F : ℂ → ℂ}

theorem direction_integrable (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (v : ℂ) :
    Integrable (fun z => fderiv ℝ F z v) :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)

theorem direction_zero (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (v : ℂ) :
    (∫ z, fderiv ℝ F z v) = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (f:=Function.const ℂ (1:ℂ)) (g:=F) (v:=v)
    (by simp) (by simpa using direction_integrable hf hc v)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ:=volume) hc)
    (fun _ _ => differentiableAt_const _) (fun z _ => hf.differentiable one_ne_zero z)
  simpa using h

def divergence (F : ℂ → ℂ) (z : ℂ) :=
  (fderiv ℝ F z 1 + Complex.I * fderiv ℝ F z Complex.I).re

theorem divergence_integral (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (divergence F) ∧ (∫ z, divergence F z) = 0 := by
  have h := (direction_integrable hf hc 1).add
    ((direction_integrable hf hc Complex.I).const_mul Complex.I)
  refine ⟨h.re,?_⟩
  have he := integral_re h
  simp only [Pi.add_apply] at he
  erw [integral_add (direction_integrable hf hc 1)
    ((direction_integrable hf hc Complex.I).const_mul Complex.I),integral_const_mul,
    direction_zero hf hc,direction_zero hf hc,mul_zero,add_zero,map_zero] at he
  exact he

end Strichartz.Slice
