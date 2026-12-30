module

public import Strichartz.GroundRatioSupport29
import all Strichartz.GroundRatioSupport29
public import Strichartz.GroundMovingLinearVariance29
import all Strichartz.GroundMovingLinearVariance29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! All linear source estimates in the same actual Gaussian ratio and
probability coordinates as the higher and quadratic moments. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Lens SpectralNextPlaneLimit
set_option maxHeartbeats 1200000

theorem source_supported_linear {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (hg : ‖g‖=1)
    (hzero : ∀ i j : ℕ,i+j<3 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0)
    (haxis : ∀ i j : ℕ,0 < i → 0 < j → i+j≤4 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0) :
    (∀ᵐ t ∂timeLaw ha,|linearMoment spatialLaw (sourceRatio ha c d g) t|≤41/100) ∧
    (∫ t,linearMoment spatialLaw (sourceRatio ha c d g) t ∂timeLaw ha)=0 ∧
    (∫ t,(linearMoment spatialLaw (sourceRatio ha c d g) t)^2 ∂timeLaw ha)≤
      ((229/1000:ℝ)*evenAmplitude (shiftedBasis ha c d) g)^2 := by
  have h0 := angular_repr_low ha c d g hzero (0,0) (by norm_num)
  have h1 := angular_repr_low ha c d g hzero (1,1) (by norm_num)
  have hcart (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i+j≤4) :
      (shiftedBasis ha c d).repr g (i,j)=0 := by
    rw [HilbertBasis.repr_apply_apply]
    exact inner_eq_zero_symm.mp (haxis i j hi hj hij)
  have hne : g≠0 := by intro h; rw [h,norm_zero] at hg; norm_num at hg
  have he : ∀ᵐ t ∂timeLaw ha,linearMoment spatialLaw (sourceRatio ha c d g) t=
      (7/3:ℝ)*(movingLinear ha c d t g).re := source_linear_real ha c d g hne
  refine ⟨?_,?_,?_⟩
  · filter_upwards [he] with t ht
    rw [ht,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7/3)]
    have hb := moving_linear_uniform ha c d t g h0 h1
    rw [hg,mul_one] at hb
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)).trans hb
  · rw [integral_congr_ae he,time_integral]
    have hh : (∫ t : ℝ,OscTime.μ a t*(7/3*(movingLinear ha c d t g).re))=
        (7/3:ℝ)*∫ t : ℝ,OscTime.μ a t*(movingLinear ha c d t g).re := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      ring
    rw [hh]
    have hm := moving_linear_real_mean ha c d g 1
    simpa only [one_mul,h0,Complex.zero_re,mul_zero] using congrArg (fun x : ℝ => (7/3)*x) hm
  · have hv := (moving_linear_variance ha c d g 1 (by simp) h0 h1
      (hcart 1 3 (by norm_num) (by norm_num) (by norm_num))
      (hcart 2 2 (by norm_num) (by norm_num) (by norm_num))
      (hcart 3 1 (by norm_num) (by norm_num) (by norm_num))).2
    rw [integral_congr_ae (he.mono fun t ht => congrArg (fun x : ℝ => x^2) ht),time_integral]
    simpa only [one_mul,mul_pow,evenAmplitude_sq] using hv

end Strichartz.LineVariation.GaussianRatio
