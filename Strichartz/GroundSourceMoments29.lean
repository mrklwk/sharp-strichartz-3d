module

public import Strichartz.GroundSpatial29
import all Strichartz.GroundSpatial29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The complete scalar/mixed-norm source estimate from its explicitly
stated weighted moments. Connecting those moments to the residual of
the original Schrödinger input is a separate spectral obligation. -/
noncomputable section
open MeasureTheory
namespace Strichartz.LineVariation

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {μ : Measure T} {ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem source_of_weighted_moments {Y : T × X → ℂ} {s M v : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1/3) (hY : Measurable Y)
    (h₂ : ∀ t, Integrable (fun x => ‖Y (t,x)‖^2) ν)
    (hp : ∀ t, Integrable (fun x => ‖Y (t,x)‖^(10/3:ℝ)) ν)
    (hR₂ : Integrable (fun t => (∫ x, ‖Y (t,x)‖^2 ∂ν)^2) μ)
    (hA : Integrable (fun t => (∫ x, ‖Y (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ)) μ)
    (hsecond : (∫ t, (∫ x, ‖Y (t,x)‖^2 ∂ν)^2 ∂μ) ≤ 3/10)
    (hhigh : (∫ t, (∫ x, ‖Y (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤ 21/20)
    (hlin : ∀ t, -(41/100:ℝ) ≤ 7/3*(∫ x, (Y (t,x)).re ∂ν))
    (hB : Integrable (fun t => spatialQuadratic ν s (fun x => Y (t,x))) μ)
    (hB₂ : Integrable (fun t => (spatialQuadratic ν s (fun x => Y (t,x)))^2) μ)
    (hM : 0 ≤ M) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hmean : M ≤ 9/25-19/500*v^2)
    (he : (∫ t, spatialQuadratic ν s (fun x => Y (t,x)) ∂μ) = 1+10/9*s*M)
    (hvar : (∫ t, (spatialQuadratic ν s (fun x => Y (t,x))-
        (∫ z, spatialQuadratic ν s (fun x => Y (z,x)) ∂μ))^2 ∂μ) ≤
      s*(229/1000*v+Real.sqrt s*(10/9*Real.sqrt (3/10-M^2)+4/9*Real.sqrt (3/20)))^2) :
    (∫ t, (max (∫ x, sourceIntegrand s (Y (t,x)) ∂ν) 0)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤
      Strichartz.Free.LineScalar.R s := by
  have hsmall : s ≤ 1 := le_trans hs' (by norm_num)
  have hsection (t : T) : AEStronglyMeasurable (fun x => Y (t,x)) ν :=
    (hY.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hW : Measurable (fun z : T × X => (1:ℂ)+(Real.sqrt s:ℂ)*Y z) :=
    measurable_const.add (hY.const_mul _)
  have hSource : Measurable (fun z : T × X => sourceIntegrand s (Y z)) := by
    unfold sourceIntegrand
    convert (Complex.continuous_re.measurable.comp hW).mul (hW.norm.pow_const (4/3:ℝ)) using 1
    funext z
    rfl
  have hQ := hSource.stronglyMeasurable.integral_prod_right' (ν:=ν)
  have hK := (hY.norm.pow_const 3).stronglyMeasurable.integral_prod_right' (ν:=ν)
  obtain ⟨hKi,hKb⟩ := mixed_cubic_bound hY h₂ hp hR₂ hA hsecond hhigh
  have hx (t : T) : 19/25 ≤ spatialQuadratic ν s (fun x => Y (t,x)) :=
    spatialQuadratic_lower hs hs' (hsection t) (h₂ t) (hlin t)
  have hsource (t : T) := spatial_source_bound hs hsmall (hsection t) (h₂ t) (hp t)
  obtain ⟨_, hb⟩ := source_from_mean_variance hQ.aestronglyMeasurable hB hB₂ hx
    hK.aestronglyMeasurable (fun t => integral_nonneg fun x => pow_nonneg (norm_nonneg _) _)
    hKi hKb.le hM hv hv' hmean hs hsmall he hvar hsource
  exact hb.trans (cubic_bound_le_barrier hs)

end Strichartz.LineVariation
