module

public import Strichartz.GroundRatioHigher29
import all Strichartz.GroundRatioHigher29
public import Strichartz.PlanarMixedHomogeneity
import all Strichartz.PlanarMixedHomogeneity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The source higher integrability hypotheses follow from the actual
nonzero planar wave; they are not assumed as input moments. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Lens

variable {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)

theorem source_higher_integrable (hg : g≠0) :
    Integrable (fun t => (∫ x,‖sourceRatio ha c d g (t,x)‖^(10/3:ℝ) ∂spatialLaw)^(3/2:ℝ))
      (timeLaw ha) :=
  Integrable.of_integral_ne_zero ((source_higher_moment ha c d g).trans_ne
    (Free.LineScalar.moment_pos hg).ne')

theorem source_spatial_integrable_volume (hg : g≠0) : ∀ᵐ t : ℝ ∂volume,
    Integrable (fun x => ‖sourceRatio ha c d g (t,x)‖^(10/3:ℝ)) spatialLaw := by
  filter_upwards [Free.LineScalar.density_pos_ae hg] with t ht
  apply Integrable.of_integral_ne_zero
  intro he
  have hh := source_higher_density ha c d g t
  rw [he,Real.zero_rpow (by norm_num : (3/2:ℝ)≠0),mul_zero] at hh
  have hp : 0<Free.LineScalar.density g t/constant := div_pos ht constant_pos
  linarith

theorem source_spatial_integrable (hg : g≠0) : ∀ᵐ t ∂timeLaw ha,
    Integrable (fun x => ‖sourceRatio ha c d g (t,x)‖^(10/3:ℝ)) spatialLaw := by
  exact (withDensity_absolutelyContinuous volume _).ae_le (source_spatial_integrable_volume ha c d g hg)

end Strichartz.LineVariation.GaussianRatio
