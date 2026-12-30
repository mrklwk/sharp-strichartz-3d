module

public import Strichartz.PolarBase
import all Strichartz.PolarBase
public import Strichartz.PolarDefs
import all Strichartz.PolarDefs
public import Strichartz.FreeGroup
import all Strichartz.FreeGroup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Area measure as radial energy times angular probability -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Strichartz.Free.Polar
open Lens

def point (z : ℝ × ℝ) : Plane₂ := WithLp.toLp 2 (√z.1 * cos z.2, √z.1 * sin z.2)

theorem continuous_point : Continuous point := by
  unfold point
  fun_prop

theorem norm_sq {ρ : ℝ} (h : 0 ≤ ρ) (θ : ℝ) : ‖point (ρ,θ)‖ ^ 2 = ρ := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖√ρ * cos θ‖ ^ 2 + ‖√ρ * sin θ‖ ^ 2 = ρ
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,mul_pow,mul_pow,
    Real.sq_sqrt h,← mul_add,Real.cos_sq_add_sin_sq,mul_one]

theorem point_lintegral {f : Plane₂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (point z) ∂energy.prod angle) = ∫⁻ x, f x := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun x => f (WithLp.toLp 2 x)
  have hp := WithLp.volume_preserving_toLp ℝ ℝ
  have hF : Measurable F := hf.comp hp.measurable
  let g : ℝ → ℝ≥0∞ := fun r =>
    ∫⁻ θ in Ioo (-π) π, F (r * cos (θ+π/2),r * sin (θ+π/2))
  rw [lintegral_prod (fun z => f (point z)) (hf.comp continuous_point.measurable).aemeasurable]
  refine Eq.trans ?_ ((energy_substitution g).trans
    ((polar_lintegral hF).trans (hp.lintegral_comp hf)))
  refine lintegral_congr fun ρ => ?_
  rw [angle,lintegral_smul_measure,smul_eq_mul]
  have hm : Measurable (fun θ : ℝ => f (point (ρ,θ))) :=
    (hf.comp continuous_point.measurable).comp measurable_prodMk_left
  exact congrArg (fun t : ℝ≥0∞ => ENNReal.ofReal (2*π)⁻¹ * t) (shift_angle hm)

theorem preserving : MeasurePreserving point (energy.prod angle) volume := by
  refine ⟨continuous_point.measurable,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf continuous_point.measurable,point_lintegral hf]

end Strichartz.Free.Polar
