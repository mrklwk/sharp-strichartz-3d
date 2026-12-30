module

public import Strichartz.MassSpace
import all Strichartz.MassSpace
public import Strichartz.SmoothMax
import all Strichartz.SmoothMax
public import Strichartz.PolarSharp
import all Strichartz.PolarSharp

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Strict positivity, homogeneity and the variational law -/
noncomputable section
open MeasureTheory Filter
namespace Strichartz.Free
open Lens
namespace Variational

theorem positive {f : H} (hf : f ≠ 0) : 0 < J f := by
  refine (nonneg f).lt_of_ne fun he => ?_
  have hz : ∀ᵐ z ∂volume, U f z = 0 := by
    have he' := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (fun _ => show 0 ≤ density _ from by unfold density; positivity))
      (finite f)).mp he.symm
    filter_upwards [he'] with z h
    change ‖U f z‖^(10/3:ℝ) = 0 at h
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) (by norm_num : (10/3:ℝ) ≠ 0)).mp h)
  rw [Measure.volume_eq_prod] at hz
  obtain ⟨t,ht⟩ := (Measure.ae_ae_of_ae_prod hz).exists
  have hv : ‖flow t f‖^2 = 0 := by
    rw [norm_square]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ht,U_slice t f] with x h h'
    simp only [← show U f (t,x) = flow t f (coord x) from h',h,norm_zero,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Pi.zero_apply]
  rw [flow_norm,sq_eq_zero_iff,norm_eq_zero] at hv
  exact hf hv

theorem scale (r : ℝ) (hr : 0 ≤ r) (f : H) : J ((r:ℂ) • f) = r^(10/3:ℝ) * J f := by
  rw [Complex.coe_smul]
  have hd := linear_U r 0 f f
  rw [zero_smul,add_zero] at hd
  unfold J mass
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hd] with z hz
  erw [hz]
  erw [zero_smul ℝ (U f z), add_zero, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr, Real.mul_rpow hr (norm_nonneg _)]

theorem law : SmoothMax.Law J (10/3:ℝ) := by
  obtain ⟨f,_,hf⟩ := nonzero_generator R3
  exact ⟨by norm_num,continuous_J,nonneg,⟨f,positive hf⟩,scale⟩

end Variational
end Strichartz.Free
