module

public import Strichartz.RotateFourier
import all Strichartz.RotateFourier
public import Strichartz.LinearVersion
import all Strichartz.LinearVersion
public import Strichartz.SpacetimeVersion
import all Strichartz.SpacetimeVersion
public import Strichartz.AttainmentDef
import all Strichartz.AttainmentDef

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Rotation invariance of the objective and the Gaussian family

Use the extended integral, so invariance holds even before boundedness
of the Strichartz operator is established.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Strichartz.Free
open Lens

private theorem total_slices (f : H) :
    total (U f) = ∫⁻ t : ℝ, ∫⁻ x : R3, ENNReal.ofReal (density (flow t f x)) := by
  unfold total
  have hm := measurable_U f
  have h : Measurable (fun z => ENNReal.ofReal (density (U f z))) := by
    unfold density
    fun_prop
  rw [Measure.volume_eq_prod,lintegral_prod _ h.aemeasurable]
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  have hv := (Lp.stronglyMeasurable (flow t f)).measurable
  have h' : Measurable (fun x => ENNReal.ofReal (density (flow t f x))) := by
    unfold density
    fun_prop
  refine Eq.trans ?_ (coord_volume.lintegral_comp h')
  apply lintegral_congr_ae
  filter_upwards [U_slice t f] with x hx
  rw [hx]

theorem rotate_total (A : Rotation) (f : H) : total (U (rotate A f)) = total (U f) := by
  rw [total_slices,total_slices]
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [flow_rotate]
  have hv := (Lp.stronglyMeasurable (flow t f)).measurable
  have h : Measurable (fun x => ENNReal.ofReal (density (flow t f x))) := by
    unfold density
    fun_prop
  refine Eq.trans ?_ (A.measurePreserving.lintegral_comp h)
  apply lintegral_congr_ae
  filter_upwards [rotate_ae A (flow t f)] with x hx
  rw [hx]
  rfl

end Strichartz.Free
