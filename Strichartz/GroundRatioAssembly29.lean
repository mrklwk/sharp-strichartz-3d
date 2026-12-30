module

public import Strichartz.GroundRatioLinear29
import all Strichartz.GroundRatioLinear29
public import Strichartz.GroundBilinearBound29
import all Strichartz.GroundBilinearBound29
public import Strichartz.GroundAlmostEverywhere29
import all Strichartz.GroundAlmostEverywhere29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Lens SpectralNextPlaneLimit

theorem source_supported_of_bilinear_cancellation {a : ℂ} (ha : 0<a.re)
    (c d : ℂ) (g : PlaneH) (hg : ‖g‖=1)
    (hzero : ∀ i j : ℕ,i+j<3 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0)
    (haxis : ∀ i j : ℕ,0 < i → 0 < j → i+j≤4 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0)
    (hB0 : (∫ t,complexSquareMoment spatialLaw (sourceRatio ha c d g) t ∂timeLaw ha)=0)
    (hB2 : (∫ t,((complexSquareMoment spatialLaw (sourceRatio ha c d g) t)^2).re ∂timeLaw ha)=0)
    {s : ℝ} (hs : 0≤s) (hs' : s≤1/3) :
    (∫ t,(max (sourceAverage ha c d g s t) 0)^(3/2:ℝ) ∂timeLaw ha)^(2/3:ℝ)≤
      Free.LineScalar.R s := by
  have hn : g≠0 := by intro h; rw [h,norm_zero] at hg; norm_num at hg
  have hY := source_ratio_measurable ha c d g
  have h₂ := source_quadratic_integrable ha c d g hn
  have hR₂ := source_second_integrable ha c d g
  obtain ⟨hω,hω1,hm,hs₂⟩ := source_supported_moments ha c d g hg hzero haxis
  obtain ⟨hLinf,hL0,hL₂⟩ := source_supported_linear ha c d g hg hzero haxis
  have hC0 := square_moment_mean_zero hY h₂ hR₂ hB0
  have hC₂ := (bilinear_bound_of_square_cancellation hY h₂ hR₂ hs₂ hB2).2
  exact source_from_spectral_moments_ae hs hs' hω hω1 hY h₂
    (source_spatial_integrable ha c d g hn) hR₂ (source_higher_integrable ha c d g hn)
    hm hs₂ (source_higher_bound ha c d g hg).le hLinf hL0 hC0 hL₂ hC₂
end Strichartz.LineVariation.GaussianRatio
