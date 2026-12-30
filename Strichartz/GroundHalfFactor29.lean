module

public import Strichartz.GroundSpectralMoments29
import all Strichartz.GroundSpectralMoments29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact real-square half-factor from a vanishing complex square mean. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.LineVariation

theorem real_square_half {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → ℂ} (hF : AEStronglyMeasurable F ν)
    (hn : Integrable (fun x => ‖F x‖^2) ν)
    (hzero : (∫ x, ((F x)^2).re ∂ν)=0) :
    Integrable (fun x => (F x).re^2) ν ∧
    (∫ x, (F x).re^2 ∂ν)=(1/2:ℝ)*(∫ x, ‖F x‖^2 ∂ν) := by
  have hr : Integrable (fun x => (F x).re^2) ν := by
    apply hn.mono' (hF.re.pow 2)
    filter_upwards with x
    change ‖(F x).re^2‖≤‖F x‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh := pow_le_pow_left₀ (abs_nonneg (F x).re) (Complex.abs_re_le_norm (F x)) 2
    simpa only [sq_abs] using hh
  have hc : Integrable (fun x => ((F x)^2).re) ν := by
    apply hn.mono' ((hF.pow 2).re)
    filter_upwards with x
    change ‖((F x)^2).re‖≤‖F x‖^2
    change |((F x)^2).re|≤‖F x‖^2
    exact (Complex.abs_re_le_norm ((F x)^2)).trans_eq (Complex.norm_pow (F x) 2)
  have he (x : Ω) : ‖F x‖^2=2*(F x).re^2-((F x)^2).re := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [pow_two,Complex.mul_re]
    ring
  have hi : (∫ x, ‖F x‖^2 ∂ν)=2*(∫ x, (F x).re^2 ∂ν) := by
    simp_rw [he]
    rw [integral_sub (hr.const_mul 2) hc,integral_const_mul,hzero,sub_zero]
  exact ⟨hr,by linarith⟩

theorem weighted_real_square_half {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → ℂ} {w : Ω → ℝ} (hF : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ x,0≤w x)
    (hn : Integrable (fun x => w x*‖F x‖^2) ν)
    (hzero : (∫ x, w x*((F x)^2).re ∂ν)=0) :
    Integrable (fun x => w x*(F x).re^2) ν ∧
    (∫ x, w x*(F x).re^2 ∂ν)=(1/2:ℝ)*(∫ x, w x*‖F x‖^2 ∂ν) := by
  let G : Ω → ℂ := fun x => (Real.sqrt (w x):ℂ)*F x
  have hG : AEStronglyMeasurable G ν :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable hw)).mul hF
  have hGn (x : Ω) : ‖G x‖^2=w x*‖F x‖^2 := by
    simp only [G,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (hw0 x)]
  have hGr (x : Ω) : (G x).re^2=w x*(F x).re^2 := by
    simp only [G,Complex.re_ofReal_mul,mul_pow,Real.sq_sqrt (hw0 x)]
  have hGc (x : Ω) : ((G x)^2).re=w x*((F x)^2).re := by
    simp only [G,mul_pow,←Complex.ofReal_pow,Complex.re_ofReal_mul,Real.sq_sqrt (hw0 x)]
  have hi : Integrable (fun x => ‖G x‖^2) ν := by simpa only [hGn] using hn
  have hz : (∫ x, ((G x)^2).re ∂ν)=0 := by simpa only [hGc] using hzero
  simpa only [hGr,hGn] using real_square_half hG hi hz

end Strichartz.LineVariation
