module

public import Strichartz.DenseOscL2
import all Strichartz.DenseOscL2
public import Strichartz.FactorFlowDilation
import all Strichartz.FactorFlowDilation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Almost-everywhere convergence for plane and line oscillators -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Strichartz.Free
open Lens

theorem planeOsc_L2 :
    ∃ T : PlaneH →ₗᵢ[ℂ] Lp ℂ 2 (angle.prod (volume : Measure Plane)),
      ∀ p, ⇑(T p) =ᵐ[angle.prod volume] fun z => planeOsc p z.1 z.2 :=
  spacetime_isometry planeOsc_measurable planeOsc_isometry

theorem lineOsc_L2 :
    ∃ T : LineH →ₗᵢ[ℂ] Lp ℂ 2 (angle.prod (volume : Measure ℝ)),
      ∀ p, ⇑(T p) =ᵐ[angle.prod volume] fun z => lineOsc p z.1 z.2 :=
  spacetime_isometry lineOsc_measurable lineOsc_isometry

theorem planeOsc_subseq {g : ℕ → PlaneH} {p : PlaneH} (h : Tendsto g atTop (𝓝 p)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂angle.prod (volume : Measure Plane),
      Tendsto (fun n => planeOsc (g (φ n)) z.1 z.2) atTop (𝓝 (planeOsc p z.1 z.2)) :=
  spacetime_subseq planeOsc_L2 h

theorem lineOsc_subseq {g : ℕ → LineH} {p : LineH} (h : Tendsto g atTop (𝓝 p)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂angle.prod (volume : Measure ℝ),
      Tendsto (fun n => lineOsc (g (φ n)) z.1 z.2) atTop (𝓝 (lineOsc p z.1 z.2)) :=
  spacetime_subseq lineOsc_L2 h

end Strichartz.Free
