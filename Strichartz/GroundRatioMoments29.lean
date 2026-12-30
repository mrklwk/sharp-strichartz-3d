module

public import Strichartz.GroundRatioPair29
import all Strichartz.GroundRatioPair29
public import Strichartz.GroundSpectralMoments29
import all Strichartz.GroundSpectralMoments29
public import Strichartz.SpectralNextTwoSecondActual
import all Strichartz.SpectralNextTwoSecondActual

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The same actual Gaussian ratio has the proved quadratic source
moments and all spatial integrability required by the scalar estimate. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens
open Strichartz.SpectralNextPlaneLimit
set_option maxHeartbeats 1200000

theorem source_quadratic {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (t : ℝ) :
    (∫ x,‖sourceRatio ha c d g (t,x)‖^2 ∂spatialLaw)=
      (5/3:ℝ)*(movingForm a c d t g g).re := by
  have he := source_pair ha c d g g t
  simp only [Complex.conj_mul',←Complex.ofReal_pow,integral_complex_ofReal] at he
  have hr := congrArg Complex.re he
  norm_num [Complex.mul_re] at hr
  exact hr

theorem source_linear {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (t : ℝ) :
    (∫ x,sourceRatio ha c d g (t,x) ∂spatialLaw)=
      (5/3:ℂ)*movingForm a c d t (shiftedBasis ha c d (0,0)) g := by
  rw [←source_pair ha c d (shiftedBasis ha c d (0,0)) g t]
  apply integral_congr_ae
  filter_upwards [(withDensity_absolutelyContinuous volume _).ae_le (point_ground_ne ha c d t)] with x hx
  simp only [sourceRatio,div_self hx,map_one,one_mul]

theorem source_mean {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) :
    (∫ t,secondMoment spatialLaw (sourceRatio ha c d g) t ∂timeLaw ha)=movingMean a c d g := by
  simp only [secondMoment,source_quadratic,time_integral,movingMean]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem source_second {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) :
    (∫ t,(secondMoment spatialLaw (sourceRatio ha c d g) t)^2 ∂timeLaw ha)=movingSecond a c d g := by
  simp only [secondMoment,source_quadratic,time_integral,movingSecond]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem source_quadratic_integrable {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (hg : g≠0) :
    ∀ᵐ t ∂timeLaw ha,Integrable (fun x => ‖sourceRatio ha c d g (t,x)‖^2) spatialLaw := by
  filter_upwards [source_spatial_integrable ha c d g hg] with t ht
  have hm : AEStronglyMeasurable (fun x => sourceRatio ha c d g (t,x)) spatialLaw :=
    ((source_ratio_measurable ha c d g).comp measurable_prodMk_left).aestronglyMeasurable
  have hmem : MemLp (fun x => sourceRatio ha c d g (t,x)) (ENNReal.ofReal (10/3:ℝ)) spatialLaw := by
    apply (integrable_norm_rpow_iff hm (by norm_num) (by finiteness)).mp
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤10/3)] using ht
  exact (memLp_two_iff_integrable_sq_norm hm).mp (hmem.mono_exponent (by norm_num))

end Strichartz.LineVariation.GaussianRatio
