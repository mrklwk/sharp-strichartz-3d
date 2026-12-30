module

public import Strichartz.MomentumChange
import all Strichartz.MomentumChange
public import Strichartz.MomentumFlow
import all Strichartz.MomentumFlow
public import Strichartz.FactorFlowSlices
import all Strichartz.FactorFlowSlices

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Jointly measurable representatives and their Fourier integrals -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Collision
open Lens
variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasureSpace X]
  [SigmaFinite (volume : Measure X)] {i : X → E}

def field (f : DimFlow.Input E) := wave momentum (DimFlow.fourier E f)

theorem field_measurable {f : DimFlow.Input E} (hf : f ∈ good E) :
    Measurable (field f) :=
  (wave_continuous continuous_momentum.measurable
    (show Integrable (⇑(DimFlow.fourier E f)) volume from hf)).measurable

theorem rep_field (h : MeasurePreserving i) {f : DimFlow.Input E} (hf : f ∈ good E)
    {u : ℝ × X → ℂ} (hm : Measurable u)
    (hu : ∀ t, ∀ᵐ x ∂volume, u (t,x) = DimFlow.flow t f (i x)) :
    u =ᵐ[volume.prod volume] field f ∘ coord i := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm
    ((field_measurable hf).comp (coord_mp h).measurable))).mpr
  filter_upwards with t
  filter_upwards [hu t,h.quasiMeasurePreserving.ae (flow_wave hf t)] with x hx hy using hx.trans hy

theorem plane_field {f : PlaneH} (hf : f ∈ good Plane₂) :
    planeRep f =ᵐ[volume.prod volume] field f ∘ coord (WithLp.toLp 2) :=
  rep_field plane_coord_preserving hf (planeRep_measurable f) (planeRep_slice f)

theorem line_field {f : LineH} (hf : f ∈ good ℝ) :
    lineRep f =ᵐ[volume.prod volume] field f ∘ coord id :=
  rep_field (MeasurePreserving.id _) hf (lineRep_measurable f) (lineRep_slice f)

end Strichartz.Free.Collision
