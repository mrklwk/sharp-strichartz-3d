module

public import Strichartz.MomentumFormula
import all Strichartz.MomentumFormula
public import Strichartz.MomentumRep
import all Strichartz.MomentumRep
public import Strichartz.PolarizedFields
import all Strichartz.PolarizedFields
public import Strichartz.UniqueUnitary
import all Strichartz.UniqueUnitary

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The polarized free moments as Gram entries of the initial-data projections -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Collision
open Lens ProductL2

def generators (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  (DimFlow.fourier E).symm '' gaussianSet E

theorem generators_image (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    DimFlow.fourier E '' generators E = gaussianSet E := by
  rw [generators, Set.image_image]
  simp

theorem pair_free {p q r s : PlaneH}
    (hp : p ∈ good Plane₂) (hq : q ∈ good Plane₂)
    (hr : r ∈ good Plane₂) (hs : s ∈ good Plane₂) :
    Integrable (fun z => star (planeRep p z * planeRep q z) *
      (planeRep r z * planeRep s z)) (volume.prod volume) ∧
    (∫ z, star (planeRep p z * planeRep q z) *
      (planeRep r z * planeRep s z) ∂volume.prod volume) =
      (↑(1/4:ℝ):ℂ) *
      ⟪pairProj (generators Plane₂) p q,pairProj (generators Plane₂) r s⟫_ℂ := by
  have h := unitary_pair (DimFlow.fourier Plane₂) (generators Plane₂) p q r s
  rw [generators_image] at h
  have hm := pair_moment
    (show Integrable (⇑(DimFlow.fourier Plane₂ p)) volume from hp)
    (show Integrable (⇑(DimFlow.fourier Plane₂ q)) volume from hq)
    (show Integrable (⇑(DimFlow.fourier Plane₂ r)) volume from hr)
    (show Integrable (⇑(DimFlow.fourier Plane₂ s)) volume from hs)
  refine transfer_integral (coord_mp plane_coord_preserving)
    ((continuous_star.measurable.comp ((field_measurable hp).mul (field_measurable hq))).mul
      ((field_measurable hr).mul (field_measurable hs))) ?_ ⟨hm.1,hm.2.trans (congrArg (fun w : ℂ => (↑(1/4:ℝ):ℂ) * w) h.symm)⟩
  filter_upwards [plane_field hp,plane_field hq,plane_field hr,plane_field hs] with z ep eq er es
  simp only [ep,eq,er,es,Function.comp_apply,Pi.mul_apply]

theorem triple_free {p q r s t u : LineH}
    (hp : p ∈ good ℝ) (hq : q ∈ good ℝ) (hr : r ∈ good ℝ)
    (hs : s ∈ good ℝ) (ht : t ∈ good ℝ) (hu : u ∈ good ℝ) :
    Integrable (fun z => star (lineRep p z * (lineRep q z * lineRep r z)) *
      (lineRep s z * (lineRep t z * lineRep u z))) (volume.prod volume) ∧
    (∫ z, star (lineRep p z * (lineRep q z * lineRep r z)) *
      (lineRep s z * (lineRep t z * lineRep u z)) ∂volume.prod volume) =
      (↑(1/(2*√3):ℝ):ℂ) *
      ⟪threeProj (generators ℝ) p q r,threeProj (generators ℝ) s t u⟫_ℂ := by
  have h := unitary_triple (DimFlow.fourier ℝ) (generators ℝ) p q r s t u
  rw [generators_image] at h
  have hm := triple_moment
    (show Integrable (⇑(DimFlow.fourier ℝ p)) volume from hp)
    (show Integrable (⇑(DimFlow.fourier ℝ q)) volume from hq)
    (show Integrable (⇑(DimFlow.fourier ℝ r)) volume from hr)
    (show Integrable (⇑(DimFlow.fourier ℝ s)) volume from hs)
    (show Integrable (⇑(DimFlow.fourier ℝ t)) volume from ht)
    (show Integrable (⇑(DimFlow.fourier ℝ u)) volume from hu)
  refine transfer_integral (coord_mp (MeasurePreserving.id (volume : Measure ℝ)))
    ((continuous_star.measurable.comp ((field_measurable hp).mul ((field_measurable hq).mul (field_measurable hr)))).mul
      ((field_measurable hs).mul ((field_measurable ht).mul (field_measurable hu)))) ?_ ⟨hm.1,hm.2.trans (congrArg (fun w : ℂ => (↑(1/(2*√3):ℝ):ℂ) * w) h.symm)⟩
  filter_upwards [line_field hp,line_field hq,line_field hr,line_field hs,line_field ht,line_field hu] with z ep eq er es et eu
  simp only [ep,eq,er,es,et,eu,Function.comp_apply,Pi.mul_apply]

end Strichartz.Free.Collision
