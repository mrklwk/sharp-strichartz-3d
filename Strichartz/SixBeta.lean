module

public import Strichartz.SixBetaPush
import all Strichartz.SixBetaPush

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Radial beta moments

At fixed total energy s, the conditional j-th moment of the squared
norm of one planar coordinate is (2s)^j divided by binomial(n+1+j,j).
The weighted pushforward transfers absolute integrability as well. -/
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace Strichartz.Free.Stability.Six

private theorem input_weight (j : ℕ) (z : Plane₂ × ℝ) (v : ℂ) :
    (ENNReal.ofReal (‖z.1‖^(2*j))).toReal • v = (↑‖z.1‖:ℂ)^(2*j)*v := by
  rw [ENNReal.toReal_ofReal (by positivity),Complex.real_smul,Complex.ofReal_pow]

private theorem output_weight (n j : ℕ) {s : ℝ} (hs : 0 < s) (v : ℂ) :
    (ENNReal.ofReal (betaWeight (n+1) j s)).toReal • v =
      (2*(s:ℂ))^j / (↑((n+1+j).choose j):ℂ) * v := by
  rw [ENNReal.toReal_ofReal (betaWeight_nonneg _ _ hs.le),Complex.real_smul,betaWeight]
  push_cast
  rfl

private theorem input_measurable (j : ℕ) :
    Measurable (fun z : Plane₂ × ℝ => ENNReal.ofReal (‖z.1‖^(2*j))) := by fun_prop

theorem radial_moment_iff (n j : ℕ) {f : ℝ → ℂ} (hf : Measurable f) :
    Integrable (fun z : Plane₂ × ℝ => (↑‖z.1‖:ℂ)^(2*j) * f (‖z.1‖^2/2+z.2))
      (V.prod (law n)) ↔
    Integrable (fun s : ℝ => (2*(s:ℂ))^j / (↑((n+1+j).choose j):ℂ) * f s) (law (n+1)) := by
  have he := (beta_push n j).integrable_comp hf.aestronglyMeasurable
  rw [integrable_withDensity_iff_integrable_smul' (input_measurable j)
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integrable_withDensity_iff_integrable_smul' (betaWeight_measurable (n+1) j).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at he
  simp only [Function.comp_apply] at he
  have hz := fun z : Plane₂ × ℝ => input_weight j z (f (‖z.1‖^2/2+z.2))
  erw [funext hz] at he
  refine he.trans (integrable_congr ?_)
  filter_upwards [law_pos (n+1)] with s hs
  exact output_weight n j hs _

theorem radial_moment_integrable (n j : ℕ) {f : ℝ → ℂ} (hf : Measurable f)
    (hi : Integrable (fun z : Plane₂ × ℝ => (↑‖z.1‖:ℂ)^(2*j) * f (‖z.1‖^2/2+z.2))
      (V.prod (law n))) :
    Integrable (fun s : ℝ => (2*(s:ℂ))^j / (↑((n+1+j).choose j):ℂ) * f s) (law (n+1)) :=
  (radial_moment_iff n j hf).mp hi

theorem radial_moment (n j : ℕ) {f : ℝ → ℂ} (hf : Measurable f)
    (hi : Integrable (fun z : Plane₂ × ℝ => (↑‖z.1‖:ℂ)^(2*j) * f (‖z.1‖^2/2+z.2))
      (V.prod (law n))) :
    (∫ z : Plane₂ × ℝ, (↑‖z.1‖:ℂ)^(2*j) * f (‖z.1‖^2/2+z.2) ∂V.prod (law n)) =
      ∫ s, (2*(s:ℂ))^j / (↑((n+1+j).choose j):ℂ) * f s ∂law (n+1) := by
  have hp := beta_push n j
  have hu := hp.integrable_comp hf.aestronglyMeasurable
  rw [integrable_withDensity_iff_integrable_smul' (input_measurable j)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hu
  simp only [Function.comp_apply] at hu
  have hz := fun z : Plane₂ × ℝ => input_weight j z (f (‖z.1‖^2/2+z.2))
  erw [funext hz] at hu
  have hi' := hu.mp hi
  rw [← hp.map_eq] at hi'
  have he := (integral_map hp.measurable.aemeasurable hi'.aestronglyMeasurable).symm
  rw [hp.map_eq,integral_withDensity_eq_integral_toReal_smul (input_measurable j)
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (betaWeight_measurable (n+1) j).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at he
  erw [funext hz] at he
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [law_pos (n+1)] with s hs
  exact output_weight n j hs _

end Strichartz.Free.Stability.Six
