module

public import Strichartz.FreeGaussian
import all Strichartz.FreeGaussian

import all Mathlib.MeasureTheory.Integral.Bochner.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.L1
import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Classical forward transform of an integrable Plancherel input
-/
noncomputable section
open MeasureTheory Real
open scoped SchwartzMap TemperedDistribution FourierTransform
namespace Strichartz.Free

theorem forward_fourier_ae (f : H) {v : R3 → ℂ}
    (he : ⇑f =ᵐ[volume] v) (hi : Integrable v) :
    ⇑(fourier f) =ᵐ[volume] 𝓕 v := by
  have hL : Continuous (fun p : R3 × R3 => (innerₗ R3) p.1 p.2) := continuous_inner
  have hc : Continuous (𝓕 v) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar hL hi
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (fourier f)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hd hg
  let φ : 𝓢(R3, ℂ) := (hg.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)
  change (∫ x, φ x • (𝓕 f) x) = ∫ x, φ x • (𝓕 v) x
  rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  refine Eq.trans (b := ∫ x, (𝓕 φ) x • v x) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  · have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ R3) (μ := volume)
      continuous_fourierChar hL φ.integrable hi
    rw [flip_innerₗ] at h
    simp only [SchwartzMap.fourier_coe]
    exact h


set_option maxHeartbeats 650000 in
theorem damped_formula {b : ℂ} (hb : 0 < b.re) (f : H) (hf : Integrable (⇑f)) (x : R3) :
    𝓕⁻ (fun ξ => packet b ξ * fourier f ξ) x =
      ∫ y, (amplitude b * Complex.exp (-(π:ℂ)^2 * (↑‖x-y‖ : ℂ)^2 / b)) * f y := by
  let a : R3 → ℂ := fun ξ => Complex.exp (↑(2*π*inner ℝ ξ x) * Complex.I)
  let v : R3 → ℂ := fun ξ => a ξ * packet b ξ
  have ha : Continuous a := by unfold a; fun_prop
  have hv : Integrable v := (packet_integrable hb).bdd_mul ha.aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall fun ξ => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  have hw (y : R3) : 𝓕 v y =
      amplitude b * Complex.exp (-(π:ℂ)^2 * (↑‖x-y‖ : ℂ)^2 / b) := by
    rw [← packet_inverse hb,fourier_eq',fourierInv_eq']
    apply integral_congr_ae
    filter_upwards with ξ
    unfold v a
    rw [smul_eq_mul,smul_eq_mul,← mul_assoc,← Complex.exp_add,inner_sub_right]
    congr 2
    push_cast
    ring
  have h : (∫ ξ, v ξ • 𝓕 (⇑f) ξ) = ∫ y, 𝓕 v y • f y := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ R3)
      continuous_fourierChar continuous_inner hv hf).symm
  simp only [hw,smul_eq_mul] at h
  rw [← h,fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [forward_fourier_ae f Filter.EventuallyEq.rfl hf] with ξ he
  rw [he,smul_eq_mul,← mul_assoc]

end Strichartz.Free
