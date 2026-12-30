module

public import Strichartz.GroundRatioPhase29
import all Strichartz.GroundRatioPhase29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Derived bounds and regularity of the actual ratio's second moment. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Lens
open Strichartz.SpectralNextPlaneLimit
set_option maxHeartbeats 1200000

theorem source_quadratic_bound {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (t : ℝ) :
    0≤secondMoment spatialLaw (sourceRatio ha c d g) t ∧
    secondMoment spatialLaw (sourceRatio ha c d g) t≤(5/3:ℝ)*‖g‖^2 := by
  refine ⟨integral_nonneg fun _ => sq_nonneg _,?_⟩
  rw [secondMoment,source_quadratic]
  have he := (Complex.re_le_norm (movingForm a c d t g g)).trans (moving_form_bound a c d t g g)
  nlinarith only [he]

theorem source_second_integrable {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) :
    Integrable (fun t => (secondMoment spatialLaw (sourceRatio ha c d g) t)^2) (timeLaw ha) := by
  have hm : Measurable (secondMoment spatialLaw (sourceRatio ha c d g)) :=
    ((source_ratio_measurable ha c d g).norm.pow_const 2).stronglyMeasurable.integral_prod_right' |>.measurable
  apply (integrable_const (((5/3:ℝ)*‖g‖^2)^2)).mono' (hm.pow_const 2).aestronglyMeasurable
  refine .of_forall fun t => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (source_quadratic_bound ha c d g t).1 (source_quadratic_bound ha c d g t).2 2

theorem source_integrable {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (hg : g≠0) :
    ∀ᵐ t ∂timeLaw ha,Integrable (fun x => sourceRatio ha c d g (t,x)) spatialLaw := by
  filter_upwards [source_quadratic_integrable ha c d g hg] with t ht
  have hm : AEStronglyMeasurable (fun x => sourceRatio ha c d g (t,x)) spatialLaw :=
    ((source_ratio_measurable ha c d g).comp measurable_prodMk_left).aestronglyMeasurable
  exact ((memLp_two_iff_integrable_sq_norm hm).mpr ht).integrable (by norm_num)

theorem source_linear_real {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (hg : g≠0) :
    ∀ᵐ t ∂timeLaw ha,linearMoment spatialLaw (sourceRatio ha c d g) t=
      (7/3:ℝ)*((5/3:ℂ)*movingForm a c d t (shiftedBasis ha c d (0,0)) g).re := by
  filter_upwards [source_integrable ha c d g hg] with t ht
  unfold linearMoment
  congr 1
  rw [←source_linear ha c d g t]
  exact Complex.reCLM.integral_comp_comm ht

end Strichartz.LineVariation.GaussianRatio
