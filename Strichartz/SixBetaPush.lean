module

public import Strichartz.SixBetaBase
import all Strichartz.SixBetaBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Pushforward of the weighted relative plane

The factor multiplying both measures after adding j auxiliary planes
is the same. The normalization on the total energy therefore leaves
only the binomial denominator. -/
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace Strichartz.Free.Stability.Six

private theorem weighted {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {T : α → β} (h : MeasurePreserving T μ ν)
    {w : β → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving T (μ.withDensity (fun x => w (T x))) (ν.withDensity w) := by
  refine ⟨h.measurable,Measure.ext_of_lintegral _ ?_⟩
  intro f hf
  rw [lintegral_map hf h.measurable]
  have hm : Measurable (fun x => f (T x)) := hf.comp h.measurable
  rw [lintegral_withDensity_eq_lintegral_mul μ (show Measurable (fun x => w (T x)) from hw.comp h.measurable) hm,
    lintegral_withDensity_eq_lintegral_mul ν hw hf]
  exact h.lintegral_comp (hw.mul hf)

theorem weighted_plane (j : ℕ) :
    MeasurePreserving (fun t : Plane₂ => ‖t‖^2/2)
      (V.withDensity (fun t => ENNReal.ofReal (‖t‖^(2*j))))
      (ENNReal.ofReal ((j.factorial:ℝ)/π^j) • law j) := by
  have hw := weighted energy_base (betaWeight_measurable 0 j).ennreal_ofReal
  rw [law_weight,zero_add] at hw
  have he (t : Plane₂) : betaWeight 0 j (‖t‖^2/2) = ‖t‖^(2*j) := by
    simp only [betaWeight,zero_add,Nat.choose_self,Nat.cast_one,div_one,pow_mul]
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [he] at hw
  exact hw

theorem beta_push (n j : ℕ) :
    MeasurePreserving (fun z : Plane₂ × ℝ => ‖z.1‖^2/2 + z.2)
      ((V.prod (law n)).withDensity (fun z => ENNReal.ofReal (‖z.1‖^(2*j))))
      ((law (n+1)).withDensity (fun t => ENNReal.ofReal (betaWeight (n+1) j t))) := by
  have hf : Measurable (fun t : Plane₂ => ENNReal.ofReal (‖t‖^(2*j))) := by fun_prop
  letI : SigmaFinite (V.withDensity (fun t => ENNReal.ofReal (‖t‖^(2*j)))) := by infer_instance
  have hp := (weighted_plane j).prod (MeasurePreserving.id (law n))
  rw [prod_withDensity_left hf,Measure.prod_smul_left] at hp
  rw [law_weight]
  have hu := law_add n j
  have ht : MeasurePreserving (fun z : ℝ × ℝ => z.1+z.2)
      (ENNReal.ofReal ((j.factorial:ℝ)/π^j) • (law j).prod (law n))
      (ENNReal.ofReal ((j.factorial:ℝ)/π^j) • law (n+1+j)) := by
    exact ⟨hu.measurable,by
      rw [Measure.map_smul,hu.map_eq]
      exact hu.measurable.aemeasurable⟩
  exact ht.comp hp

end Strichartz.Free.Stability.Six
