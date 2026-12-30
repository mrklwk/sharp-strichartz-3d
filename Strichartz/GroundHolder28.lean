module

public import Strichartz.GroundSource28
import all Strichartz.GroundSource28
public import Strichartz.LineVariationIntegral
import all Strichartz.LineVariationIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Holder's inequality for the actual first variation, with all
integrability hypotheses discharged and the exact normalization. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.LineScalar
open Lens Variational
set_option maxHeartbeats 1600000

theorem firstVariation_holder (p q : PlaneH) :
    firstVariation p q ≤ (moment p)^(1/3:ℝ)*sourceHeight p q := by
  let A := fun t:ℝ => √(Strichartz.mass volume (fun x => planeRep p (t,x)))
  let B := fun t:ℝ => max (groundSource p q t) 0
  have hA : Measurable A :=
    (((planeRep_measurable p).norm.pow_const (10/3:ℝ)).stronglyMeasurable.integral_prod_right').measurable.sqrt
  have hB : Measurable B := (source_measurable p q).max measurable_const
  have hAn (t:ℝ) : 0≤A t := sqrt_nonneg _
  have hBn (t:ℝ) : 0≤B t := le_max_right _ _
  have hAc (t:ℝ) : (A t)^(3:ℝ)=density p t := by
    rw [show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast,density_eq]
  have hiA : Integrable (fun t => (A t)^(3:ℝ)) := by
    simpa only [hAc] using density_integrable p
  have hiB : Integrable (fun t => (B t)^(3/2:ℝ)) := source_power_integrable p q
  have hAm : MemLp A (ENNReal.ofReal 3) volume := by
    apply (integrable_norm_rpow_iff hA.aestronglyMeasurable (by norm_num) (by simp)).mp
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3),Real.norm_of_nonneg (hAn _)] using hiA
  have hBm : MemLp B (ENNReal.ofReal (3/2:ℝ)) volume := by
    apply (integrable_norm_rpow_iff hB.aestronglyMeasurable (by norm_num) (by simp)).mp
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3/2),Real.norm_of_nonneg (hBn _)] using hiB
  have hpq : Real.HolderConjugate 3 (3/2) := by rw [Real.holderConjugate_iff]; norm_num
  letI := hpq.ennrealOfReal
  have hiAB : Integrable (fun t => A t*B t) := hAm.integrable_mul hBm
  have hmono : (∫ t, variationDensity p q t) ≤ ∫ t, A t*B t := by
    apply integral_mono (variation_integrable p q) hiAB
    intro t
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hAn t)
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (.of_forall hAn) (.of_forall hBn) hAm hBm
  have ha : 0 ≤ ∫ t, density p t := integral_nonneg fun t => by unfold density Strichartz.mass; positivity
  have hb : 0 ≤ ∫ t, (B t)^(3/2:ℝ) := integral_nonneg fun t => Real.rpow_nonneg (hBn t) _
  have hc : constant^(1/3:ℝ)*constant^(2/3:ℝ)=constant := by
    rw [← Real.rpow_add constant_pos]; norm_num
  calc
    firstVariation p q ≤ ((∫ t, A t*B t)/constant) := div_le_div_of_nonneg_right hmono constant_pos.le
    _ ≤ ((∫ t, density p t)^(1/3:ℝ)*(∫ t, (B t)^(3/2:ℝ))^(2/3:ℝ))/constant := by
      apply div_le_div_of_nonneg_right _ constant_pos.le
      simpa only [hAc,show (1/(3/2):ℝ)=2/3 by norm_num] using hhold
    _ = (moment p)^(1/3:ℝ)*sourceHeight p q := by
      rw [moment_integral,sourceHeight,Real.div_rpow ha constant_pos.le,Real.div_rpow hb constant_pos.le]
      rw [div_mul_div_comm,hc]

end Strichartz.Free.LineScalar

namespace Strichartz.Free.Decomposition
open LineScalar Gauss
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}

theorem variation_of_source (hp : d.BestLine a p) (hu : 0<d.miss p)
    (hb : ∀ z:ℝ, 0<z → z≤1/4 → sourceHeight (d.planeCurve p z) (lineSquare p) ≤
      (1-z)^(7/6:ℝ)*LineScalar.R (z/(1-z))) : d.VariationBound p := by
  apply d.variation_of_ground_integral hp hu
  intro z hz hz'
  calc
    _ ≤ (moment (d.planeCurve p z))^(1/3:ℝ)*sourceHeight (d.planeCurve p z) (lineSquare p) :=
      firstVariation_holder _ _
    _ ≤ (moment (d.planeCurve p z))^(1/3:ℝ)*((1-z)^(7/6:ℝ)*LineScalar.R (z/(1-z))) :=
      mul_le_mul_of_nonneg_left (hb z hz hz') (Real.rpow_nonneg (moment_nonneg _) _)
    _ = _ := by ring

end Strichartz.Free.Decomposition
