module

public import Strichartz.FactorFlowCoords
import all Strichartz.FactorFlowCoords
public import Strichartz.ProductContinuity
import all Strichartz.ProductContinuity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Separated inputs in plane and line coordinates -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free
open ProductL2

def separatedInput (g : PlaneH) (v : LineH) : H := joinL2 (tensor g v)

theorem factor_ae (g : PlaneH) (v : LineH) :
    ∀ᵐ x ∂(volume : Measure R3), separatedInput g v x = g x.ofLp.1 * v x.ofLp.2 := by
  filter_upwards [joinL2_ae (tensor g v), split_preserving.quasiMeasurePreserving.ae
    (tensor_ae g v)] with x ha hb
  exact ha.trans hb

theorem factor_norm (g : PlaneH) (v : LineH) : ‖separatedInput g v‖ = ‖g‖ * ‖v‖ :=
  (joinL2.norm_map _).trans (norm_tensor g v)

theorem factor_inner (g g' : PlaneH) (v v' : LineH) :
    ⟪separatedInput g v,separatedInput g' v'⟫_ℂ = ⟪g,g'⟫_ℂ * ⟪v,v'⟫_ℂ :=
  (joinL2.inner_map_map _ _).trans (inner_tensor g g' v v')

theorem continuous_factor : Continuous (fun z : PlaneH × LineH => separatedInput z.1 z.2) :=
  joinL2.continuous.comp (continuous_tensor volume volume)

end Strichartz.Free
