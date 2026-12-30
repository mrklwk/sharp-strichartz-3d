module

public import Strichartz.DualLimit
import all Strichartz.DualLimit
public import Strichartz.DualPass
import all Strichartz.DualPass
public import Strichartz.SpaceTimeControl
import all Strichartz.SpaceTimeControl
public import Strichartz.TTOutput
import all Strichartz.TTOutput

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A finite spacetime bound for all complex L² data in three dimensions -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Lens

theorem finite_rep :
    ∃ C : ℝ, 0 < C ∧ ∀ f : H, Integrable (fun z => density (rep f z)) ∧
      mass volume (rep f) ≤ C * ‖f‖^(10/3:ℝ) := by
  obtain ⟨C,hC,hh⟩ := truncated_of_dual free_dual_control
  refine ⟨C,hC,fun f => ?_⟩
  have hm : Measurable (rep f) :=
    (Strichartz.Space.spacetimeVersion (continuous_flow f)).choose_spec.1
  exact DualCut.limit hm (by positivity) (hh f)

theorem spacetime_coords :
    MeasurePreserving (fun z : ℝ × Lens.Space => (z.1,coord z.2)) volume volume := by
  rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod coord_volume

theorem finite_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ f : H, Integrable (fun z => density (U f z)) ∧
      mass volume (U f) ≤ C * ‖f‖^(10/3:ℝ) := by
  obtain ⟨C,hC,hh⟩ := finite_rep
  refine ⟨C,hC,fun f => ?_⟩
  have h := spacetime_coords
  have hi := (hh f).1
  refine ⟨h.integrable_comp_of_integrable hi,?_⟩
  refine le_trans (le_of_eq ?_) (hh f).2
  calc
    _ = ∫ z, density (rep f z) ∂Measure.map (fun z : ℝ × Lens.Space => (z.1,coord z.2)) volume :=
      (integral_map h.measurable.aemeasurable
        (by rw [h.map_eq]; exact hi.aestronglyMeasurable)).symm
    _ = _ := by rw [h.map_eq]; rfl

theorem nonsharp : Nonsharp := by
  obtain ⟨C,_,h⟩ := finite_bound
  exact ⟨C,h⟩

end Strichartz.Free
