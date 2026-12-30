module

public import Strichartz.DualCut
import all Strichartz.DualCut
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import all Mathlib.MeasureTheory.Integral.Lebesgue.Add

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exhaustion of spacetime before assuming integrability -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Strichartz.Free.DualCut
open Lens
variable {u : Z → ℂ}

def approx (u : Z → ℂ) (n : ℕ) (z : Z) : ℝ≥0∞ :=
  ENNReal.ofReal (weight u (n+1) z)

theorem mono (u : Z → ℂ) : Monotone (approx u) := by
  intro m n h z
  have he : (m:ℝ)+1 ≤ n+1 := by exact_mod_cast Nat.add_le_add_right h 1
  apply ENNReal.ofReal_le_ofReal
  by_cases hz : z ∈ region u (m+1)
  · have hn : z ∈ region u (n+1) :=
      ⟨hz.1.trans he,(inv_anti₀ (by positivity) he).trans hz.2.1,hz.2.2.trans he⟩
    simp only [weight,Set.indicator_of_mem hz,Set.indicator_of_mem hn,le_refl]
  · rw [weight,Set.indicator_of_notMem hz]
    exact weight_nonneg _ _ _

theorem sup_eq (u : Z → ℂ) :
    (⨆ n : ℕ, approx u n) = (fun z => ENNReal.ofReal (density (u z))) := by
  funext z
  rw [iSup_apply]
  apply le_antisymm
  · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
    by_cases h : z ∈ region u (n+1)
    · simp [weight,h]
    · simp only [weight,Set.indicator_of_notMem h,density]
      positivity
  · by_cases hz : u z = 0
    · simp [hz,density,Real.zero_rpow (by norm_num : (10/3:ℝ) ≠ 0)]
    obtain ⟨n,hn⟩ := exists_nat_gt (max ‖z‖ (max ‖u z‖ ‖u z‖⁻¹))
    have he := hn.trans (by linarith : (n:ℝ) < (n:ℝ)+1)
    rw [max_lt_iff,max_lt_iff] at he
    have hr : z ∈ region u (n+1) := by
      refine ⟨he.1.le,?_,he.2.1.le⟩
      rw [← inv_inv ‖u z‖]
      exact inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hz)) he.2.2.le
    apply le_iSup_of_le n
    simp [approx,weight,hr]

theorem limit (h : Measurable u) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ R : ℝ, 0 < R → (∫ z, weight u R z) ≤ A) :
    Integrable (fun z => density (u z)) ∧ (∫ z, density (u z)) ≤ A := by
  have hs : (∫⁻ z, ENNReal.ofReal (density (u z))) ≤ ENNReal.ofReal A := by
    have he := lintegral_iSup (μ := volume) (f := approx u)
      (fun n => (weight_meas h ((n:ℝ)+1)).ennreal_ofReal) (mono u)
    have hsup (z : Z) : (⨆ n, approx u n z) = ENNReal.ofReal (density (u z)) := by
      simpa only [iSup_apply] using congrFun (sup_eq u) z
    simp_rw [hsup] at he
    refine he.trans_le (iSup_le fun n => ?_)
    unfold approx
    rw [← ofReal_integral_eq_lintegral_ofReal (weight_int h _) (ae_of_all _ (weight_nonneg _ _))]
    exact ENNReal.ofReal_le_ofReal (hb _ (by positivity))
  have hm : Measurable (fun z => density (u z)) := h.norm.pow_const (10/3:ℝ)
  have hn : 0 ≤ᵐ[volume] fun z => density (u z) :=
    ae_of_all _ fun z => by unfold density; positivity
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
    (ne_of_lt (hs.trans_lt ENNReal.ofReal_lt_top)),?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal ha)

end Strichartz.Free.DualCut
