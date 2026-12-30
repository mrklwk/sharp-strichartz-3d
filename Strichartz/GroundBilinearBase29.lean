module

public import Strichartz.GroundRatioMoments29
import all Strichartz.GroundRatioMoments29
public import Strichartz.GroundBilinearLimit29
import all Strichartz.GroundBilinearLimit29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Fixed-time linearity and actual spatial L2 bounds for the physical
Gaussian source ratio. These are derived from the free-flow L2 input. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens SpectralNextPlaneLimit

variable {a : ℂ} (ha : 0<a.re) (c d : ℂ)

theorem plane_rep_linear_slice (z w : ℂ) (f g : PlaneH) (t : ℝ) :
    ∀ᵐ x : Space ∂volume,planeRep (z • f+w • g) (t,x)=
      z*planeRep f (t,x)+w*planeRep g (t,x) := by
  have he : planeFlow t (z • f+w • g)=z • planeFlow t f+w • planeFlow t g :=
    DimFlow.flow_linear t z w f g
  have hi : ∀ᵐ y : Plane₂ ∂volume,planeFlow t (z • f+w • g) y=
      z*planeFlow t f y+w*planeFlow t g y := by
    rw [he]
    filter_upwards [Lp.coeFn_add (z • planeFlow t f) (w • planeFlow t g),
      Lp.coeFn_smul z (planeFlow t f),Lp.coeFn_smul w (planeFlow t g)] with y hy hz hw
    rw [hy,Pi.add_apply,hz,hw,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  filter_upwards [planeRep_slice (z • f+w • g) t,planeRep_slice f t,planeRep_slice g t,
    plane_coord_preserving.quasiMeasurePreserving.ae hi] with x hx hf hg hh
  rw [hx,hf,hg,hh]

theorem source_ratio_linear (z w : ℂ) (f g : PlaneH) (t : ℝ) :
    ∀ᵐ x ∂spatialLaw,sourceRatio ha c d (z • f+w • g) (t,x)=
      z*sourceRatio ha c d f (t,x)+w*sourceRatio ha c d g (t,x) := by
  have he := QuasiMeasurePreserving.ae (point_qmp ha c d t) (plane_rep_linear_slice z w f g t)
  filter_upwards [(withDensity_absolutelyContinuous volume _).ae_le he] with x hx
  unfold sourceRatio
  rw [hx]
  ring

theorem source_ratio_zero (t : ℝ) :
    ∀ᵐ x ∂spatialLaw,sourceRatio ha c d 0 (t,x)=0 := by
  have he := source_ratio_linear ha c d 0 0 (0:PlaneH) 0 t
  simpa only [zero_smul,add_zero,zero_mul] using he

theorem source_ratio_memLp_two (g : PlaneH) :
    ∀ᵐ t : ℝ ∂volume,MemLp (fun x => sourceRatio ha c d g (t,x)) 2 spatialLaw := by
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => sourceRatio ha c d g (t,x)) spatialLaw :=
    ((source_ratio_measurable ha c d g).comp measurable_prodMk_left).aestronglyMeasurable
  by_cases hg : g=0
  · subst g
    exact .of_forall fun t => (memLp_congr_ae (source_ratio_zero ha c d t)).mpr (memLp_const (0:ℂ))
  filter_upwards [source_spatial_integrable_volume ha c d g hg] with t ht
  have hmem : MemLp (fun x => sourceRatio ha c d g (t,x)) (ENNReal.ofReal (10/3:ℝ)) spatialLaw := by
    apply (integrable_norm_rpow_iff (hm t) (by norm_num) (by finiteness)).mp
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤10/3)] using ht
  exact hmem.mono_exponent (by norm_num)

theorem source_quadratic_norm_bound (g : PlaneH) (t : ℝ) :
    (∫ x,‖sourceRatio ha c d g (t,x)‖^2 ∂spatialLaw)≤(5/3:ℝ)*‖g‖^2 := by
  rw [source_quadratic]
  have he := (Complex.re_le_norm (movingForm a c d t g g)).trans (moving_form_bound a c d t g g)
  simpa only [sq] using mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤5/3)

def sourceBilinear (f g : PlaneH) (t : ℝ) : ℂ :=
  ∫ x,sourceRatio ha c d f (t,x)*sourceRatio ha c d g (t,x) ∂spatialLaw

def sourceSquare (g : PlaneH) (t : ℝ) : ℂ :=
  ∫ x,(sourceRatio ha c d g (t,x))^2 ∂spatialLaw

theorem source_square_bilinear (g : PlaneH) (t : ℝ) :
    sourceSquare ha c d g t=sourceBilinear ha c d g g t := by simp only [sourceSquare,sourceBilinear,sq]

theorem source_square_measurable (g : PlaneH) : Measurable (sourceSquare ha c d g) := by
  exact ((source_ratio_measurable ha c d g).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

end Strichartz.LineVariation.GaussianRatio
