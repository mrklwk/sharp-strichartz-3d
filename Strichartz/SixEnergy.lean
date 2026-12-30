module

public import Strichartz.SixEnergyBase
import all Strichartz.SixEnergyBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Adding a plane to the radial energy

A translate of the half-line starts at the energy s already present.
At fixed total energy t the possible values of s therefore have
measure `law n (Iio t)`. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Strichartz.Free.Stability.Six
open Strichartz.Free.Six.Radial

private def sectionFn (f : ℝ → ℝ≥0∞) (s t : ℝ) :=
  (Iio t).indicator (fun _ => f t) s

private theorem section_measurable {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (sectionFn f)) := by
  exact (hf.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)

private theorem translate {f : ℝ → ℝ≥0∞} (hf : Measurable f) {s : ℝ} (hs : 0 < s) :
    (∫⁻ t, f (t+s) ∂halfLine) = ∫⁻ t, sectionFn f s t ∂halfLine := by
  have hm := (measurePreserving_add_right volume s).restrict_preimage
    (measurableSet_Ioi (a := s))
  rw [show (fun t : ℝ => t+s) ⁻¹' Ioi s = Ioi 0 by ext t; simp] at hm
  change _ = ∫⁻ t, (Ioi s).indicator f t ∂halfLine
  rw [lintegral_indicator measurableSet_Ioi,halfLine,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hs.le)]
  exact hm.lintegral_comp hf

theorem law_sum (n : ℕ) :
    MeasurePreserving (fun z : ℝ × ℝ => z.1 + z.2) ((law 0).prod (law n)) (law (n+1)) := by
  have hm : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := by fun_prop
  refine ⟨hm,Measure.ext_of_lintegral _ ?_⟩
  intro f hf
  let u := ENNReal.ofReal (2*π)
  have hs := section_measurable hf
  rw [lintegral_map hf hm,lintegral_prod_symm (fun z : ℝ × ℝ => f (z.1+z.2)) (hf.comp hm).aemeasurable]
  calc
    _ = ∫⁻ s, u * (∫⁻ t, sectionFn f s t ∂halfLine) ∂law n := by
      apply lintegral_congr_ae
      filter_upwards [law_pos n] with s hs
      rw [law_zero,lintegral_smul_measure,smul_eq_mul]
      exact congrArg (u * ·) (translate hf hs)
    _ = u * (∫⁻ t, ∫⁻ s, sectionFn f s t ∂law n ∂halfLine) := by
      rw [lintegral_const_mul u hs.lintegral_prod_right,lintegral_lintegral_swap hs.aemeasurable]
    _ = _ := by
      conv_rhs =>
        rw [law,lintegral_withDensity_eq_lintegral_mul halfLine
          (rho_continuous _).measurable.ennreal_ofReal hf]
      have hmeas : Measurable (fun t => ∫⁻ s, sectionFn f s t ∂law n) :=
        hs.lintegral_prod_left
      rw [← lintegral_const_mul u hmeas]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      simp only [sectionFn]
      rw [Pi.mul_apply,lintegral_indicator_const measurableSet_Iio,
        mul_comm (f t),← mul_assoc,law_cumulative n ht]

theorem energy_step (n : ℕ) :
    MeasurePreserving (fun z : Plane₂ × ℝ => ‖z.1‖^2/2+z.2)
      (volume.prod (law n)) (law (n+1)) :=
  (law_sum n).comp (energy_base.prod (MeasurePreserving.id (law n)))

end Strichartz.Free.Stability.Six
