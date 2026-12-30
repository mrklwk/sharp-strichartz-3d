module

public import Strichartz.FactorFlowGroup
import all Strichartz.FactorFlowGroup
public import Strichartz.SpacetimeVersion
import all Strichartz.SpacetimeVersion

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Jointly measurable representatives on the plane and the line -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free
open Lens

def planeFlow (t : ℝ) (g : PlaneH) := DimFlow.flow t g
def lineFlow (t : ℝ) (v : LineH) := DimFlow.flow t v
theorem planeFlow_norm (t : ℝ) (g : PlaneH) : ‖planeFlow t g‖ = ‖g‖ :=
  DimFlow.flow_norm t g
theorem lineFlow_norm (t : ℝ) (v : LineH) : ‖lineFlow t v‖ = ‖v‖ :=
  DimFlow.flow_norm t v

theorem planeFlow_inner (t : ℝ) (g u : PlaneH) :
    ⟪planeFlow t g,planeFlow t u⟫_ℂ = ⟪g,u⟫_ℂ := DimFlow.inner_flow t g u
theorem lineFlow_inner (t : ℝ) (v w : LineH) :
    ⟪lineFlow t v,lineFlow t w⟫_ℂ = ⟪v,w⟫_ℂ := DimFlow.inner_flow t v w

theorem plane_coord_preserving : MeasurePreserving (WithLp.toLp 2 : Plane → Plane₂) :=
  WithLp.volume_preserving_toLp ℝ ℝ

def planeRep (g : PlaneH) (z : ℝ × Plane) :=
  (Strichartz.Space.spacetimeVersion (DimFlow.continuous_flow g)).choose (z.1,WithLp.toLp 2 z.2)

def lineRep (v : LineH) : ℝ × ℝ → ℂ :=
  (Strichartz.Space.spacetimeVersion (DimFlow.continuous_flow v)).choose

theorem planeRep_measurable (g : PlaneH) : Measurable (planeRep g) :=
  (Strichartz.Space.spacetimeVersion (DimFlow.continuous_flow g)).choose_spec.1.comp
    (measurable_fst.prodMk (plane_coord_preserving.measurable.comp measurable_snd))
theorem lineRep_measurable (v : LineH) : Measurable (lineRep v) :=
  (Strichartz.Space.spacetimeVersion (DimFlow.continuous_flow v)).choose_spec.1

theorem planeRep_slice (g : PlaneH) (t : ℝ) :
    ∀ᵐ x ∂(volume : Measure Plane), planeRep g (t,x) = planeFlow t g (WithLp.toLp 2 x) :=
  plane_coord_preserving.quasiMeasurePreserving.ae
    ((Strichartz.Space.spacetimeVersion (DimFlow.continuous_flow g)).choose_spec.2 t)

theorem lineRep_slice (v : LineH) (t : ℝ) :
    ∀ᵐ x ∂volume, lineRep v (t,x) = lineFlow t v x :=
  (Strichartz.Space.spacetimeVersion (DimFlow.continuous_flow v)).choose_spec.2 t

def planeFirst (g : PlaneH) (θ : ℝ) (x : Plane) : ℂ :=
  Complex.exp (↑((2*θ-(x.1^2+x.2^2)*tan θ)/2:ℝ) * Complex.I) *
    ↑((cos θ)⁻¹) * planeRep g (time θ, (cos θ)⁻¹ • x)

def lineFirst (v : LineH) (θ x : ℝ) : ℂ :=
  Complex.exp (↑((θ-x^2*tan θ)/2:ℝ) * Complex.I) *
    ↑(((cos θ)^(1/2:ℝ))⁻¹) * lineRep v (time θ, (cos θ)⁻¹ • x)

def planeOsc (g : PlaneH) (θ : ℝ) (x : Plane) : ℂ := by
  classical
  exact if θ ∈ window then planeFirst g θ x else planeFirst g (θ-π) (-x)

def lineOsc (v : LineH) (θ x : ℝ) : ℂ := by
  classical
  exact if θ ∈ window then lineFirst v θ x else lineFirst v (θ-π) (-x)

theorem planeOsc_measurable (g : PlaneH) :
    Measurable (fun z : ℝ × Plane => planeOsc g z.1 z.2) := by
  have hm := planeRep_measurable g
  simp only [planeOsc]
  refine Measurable.ite (measured.preimage measurable_fst) ?_ ?_
  all_goals unfold planeFirst time
  all_goals simp only [Real.tan_eq_sin_div_cos]
  all_goals fun_prop

theorem lineOsc_measurable (v : LineH) :
    Measurable (fun z : ℝ × ℝ => lineOsc v z.1 z.2) := by
  have hm := lineRep_measurable v
  simp only [lineOsc]
  refine Measurable.ite (measured.preimage measurable_fst) ?_ ?_
  all_goals unfold lineFirst time
  all_goals simp only [Real.tan_eq_sin_div_cos]
  all_goals fun_prop
end Strichartz.Free
