module

public import Strichartz.GroundHalfFactor29
import all Strichartz.GroundHalfFactor29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The bilinear second-moment bound follows from complex-square
cancellation and the already proved squared quadratic moment. -/
noncomputable section
open MeasureTheory
namespace Strichartz.LineVariation

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {μ : Measure T} {ν : Measure X}

def complexSquareMoment (ν : Measure X) (Y : T × X → ℂ) (t : T) : ℂ :=
  ∫ x,(Y (t,x))^2 ∂ν

theorem bilinear_bound_of_square_cancellation [SFinite ν] {Y : T × X → ℂ}
    (hY : Measurable Y)
    (h₂ : ∀ᵐ t ∂μ,Integrable (fun x => ‖Y (t,x)‖^2) ν)
    (hR₂ : Integrable (fun t => (secondMoment ν Y t)^2) μ)
    (hRbound : (∫ t,(secondMoment ν Y t)^2 ∂μ)≤3/10)
    (hzero : (∫ t,((complexSquareMoment ν Y t)^2).re ∂μ)=0) :
    Integrable (fun t => (squareMoment ν Y t)^2) μ ∧
      (∫ t,(squareMoment ν Y t)^2 ∂μ)≤3/20 := by
  let B := complexSquareMoment ν Y
  have hB : AEStronglyMeasurable B μ :=
    (hY.pow_const 2).stronglyMeasurable.integral_prod_right' (ν:=ν) |>.aestronglyMeasurable
  have hb (t : T) : ‖B t‖≤secondMoment ν Y t := by
    calc
      _ ≤ ∫ x,‖(Y (t,x))^2‖ ∂ν := norm_integral_le_integral_norm (μ:=ν) _
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        exact Complex.norm_pow (Y (t,x)) 2
  have hb₂ (t : T) : ‖B t‖^2≤(secondMoment ν Y t)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hb t) 2
  have hi : Integrable (fun t => ‖B t‖^2) μ := by
    apply hR₂.mono' (hB.norm.pow 2)
    filter_upwards with t
    change ‖‖B t‖^2‖≤(secondMoment ν Y t)^2
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb₂ t
  have he : (fun t => squareMoment ν Y t)=ᵐ[μ](fun t => (B t).re) := by
    filter_upwards [h₂] with t ht
    have hm : AEStronglyMeasurable (fun x => (Y (t,x))^2) ν :=
      ((hY.comp measurable_prodMk_left).pow_const 2).aestronglyMeasurable
    have hy : Integrable (fun x => (Y (t,x))^2) ν := by
      apply ht.mono' hm
      filter_upwards with x
      simp only [Complex.norm_pow,le_refl]
    exact integral_re hy
  obtain ⟨hr,hh⟩ := real_square_half hB hi hzero
  have hc : Integrable (fun t => (squareMoment ν Y t)^2) μ :=
    hr.congr (he.symm.fun_comp (fun r : ℝ => r^2))
  refine ⟨hc,?_⟩
  have hInt : (∫ t,(squareMoment ν Y t)^2 ∂μ)=(∫ t,(B t).re^2 ∂μ) :=
    integral_congr_ae (he.fun_comp (fun r : ℝ => r^2))
  rw [hInt,hh]
  have hnorm : (∫ t,‖B t‖^2 ∂μ)≤3/10 :=
    (integral_mono_ae hi hR₂ (.of_forall hb₂)).trans hRbound
  linarith

theorem square_moment_mean_zero [IsProbabilityMeasure μ] [SFinite ν]
    {Y : T × X → ℂ} (hY : Measurable Y)
    (h₂ : ∀ᵐ t ∂μ,Integrable (fun x => ‖Y (t,x)‖^2) ν)
    (hR₂ : Integrable (fun t => (secondMoment ν Y t)^2) μ)
    (hzero : (∫ t,complexSquareMoment ν Y t ∂μ)=0) :
    (∫ t,squareMoment ν Y t ∂μ)=0 := by
  let B := complexSquareMoment ν Y
  have hB : AEStronglyMeasurable B μ :=
    (hY.pow_const 2).stronglyMeasurable.integral_prod_right' (ν:=ν) |>.aestronglyMeasurable
  have hR : AEStronglyMeasurable (secondMoment ν Y) μ :=
    (hY.norm.pow_const 2).stronglyMeasurable.integral_prod_right' (ν:=ν) |>.aestronglyMeasurable
  have hRi := (memLp_two hR hR₂).integrable (by norm_num : (1:ENNReal)≤2)
  have hi : Integrable B μ := by
    apply hRi.mono' hB
    filter_upwards with t
    calc
      _ ≤ ∫ x,‖(Y (t,x))^2‖ ∂ν := norm_integral_le_integral_norm (μ:=ν) _
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        exact Complex.norm_pow (Y (t,x)) 2
  have he : (fun t => squareMoment ν Y t)=ᵐ[μ](fun t => (B t).re) := by
    filter_upwards [h₂] with t ht
    have hm : AEStronglyMeasurable (fun x => (Y (t,x))^2) ν :=
      ((hY.comp measurable_prodMk_left).pow_const 2).aestronglyMeasurable
    have hy : Integrable (fun x => (Y (t,x))^2) ν := by
      apply ht.mono' hm
      filter_upwards with x
      simp only [Complex.norm_pow,le_refl]
    exact integral_re hy
  calc
    _ = ∫ t,(B t).re ∂μ := integral_congr_ae he
    _ = (∫ t,B t ∂μ).re := integral_re hi
    _ = 0 := by
      change (∫ t,complexSquareMoment ν Y t ∂μ).re=0
      rw [hzero,Complex.zero_re]

end Strichartz.LineVariation
