module

public import Strichartz.TTOutput
import all Strichartz.TTOutput

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Finite attainment measured by the nonnegative extended integral -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Strichartz.Lens
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H → ℝ × Space → ℂ} {F : H}

def total (u : ℝ × Space → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (density (u z))

def Attains (U : H → ℝ × Space → ℂ) (F : H) :=
  ‖F‖ = 1 ∧ total (U F) ≠ ∞ ∧ ∀ g, ‖g‖ = 1 → total (U g) ≤ total (U F)

theorem total_real {u : ℝ × Space → ℂ} (hm : Measurable u) :
    mass volume u = (total u).toReal ∧
      (total u ≠ ∞ ↔ Integrable (fun z => density (u z))) := by
  have hn : 0 ≤ᵐ[volume] (fun z => density (u z)) :=
    Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hmeas : Measurable (fun z => density (u z)) := by unfold density; fun_prop
  exact ⟨integral_eq_lintegral_of_nonneg_ae hn hmeas.aestronglyMeasurable,
    lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hn⟩

end Strichartz.Lens
