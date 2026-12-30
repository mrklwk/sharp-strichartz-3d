module

public import Strichartz.DualPair
import all Strichartz.DualPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A uniform bound for every truncation -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open DualCut
theorem truncated_of_dual (h : DualControl) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : H, ∀ R : ℝ, 0 < R →
      (∫ z, weight (rep f) R z) ≤ C * ‖f‖^(10/3:ℝ) := by
  obtain ⟨A,hA,hh⟩ := h
  refine ⟨A^(10/3:ℝ),by positivity,?_⟩
  intro f R hR
  have hm : Measurable (rep f) :=
    (Strichartz.Space.spacetimeVersion (continuous_flow f)).choose_spec.1
  let M := ∫ z, weight (rep f) R z
  change M ≤ _
  rcases le_or_gt M 0 with he|he
  · exact he.trans (by positivity)
  let c := M^(-(7/10):ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hn : (∫ z, ‖test (rep f) R c z‖^(10/7:ℝ)) = 1 := by
    rw [norming _ hR hc]
    exact normalize he
  have hk := hh f _ (test_cut hm hR hc) hn.le
  rw [pairing,Complex.norm_real] at hk
  rw [← Real.mul_rpow hA.le (norm_nonneg _)]
  exact recover he (by positivity) ((le_abs_self _).trans hk)

end Strichartz.Free
