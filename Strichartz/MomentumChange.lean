module

public import Strichartz.UniqueMomentum
import all Strichartz.UniqueMomentum
public import Mathlib.MeasureTheory.Integral.Prod
import all Mathlib.MeasureTheory.Integral.Prod

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The space-time coordinates used by the Fourier inversion formula -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Collision

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasureSpace X]
  [SigmaFinite (volume : Measure X)] {i : X → E}

def coord (i : X → E) (z : ℝ × X) : Spacetime E := WithLp.toLp 2 (-i z.2,-z.1)

theorem coord_mp (h : MeasurePreserving i) :
    MeasurePreserving (coord i) (volume.prod volume) volume := by
  have h₁ : MeasurePreserving (fun z : ℝ × X => (i z.2,z.1))
      (volume.prod volume) (volume.prod volume) :=
    (h.prod (MeasurePreserving.id (volume : Measure ℝ))).comp Measure.measurePreserving_swap
  exact (Measure.measurePreserving_neg (volume : Measure (Spacetime E))).comp
    ((WithLp.volume_preserving_toLp E ℝ).comp h₁)

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    {j : A → B}

theorem transfer_integral (h : MeasurePreserving j μ ν) {u : B → ℂ} {v : A → ℂ} {c : ℂ}
    (hm : Measurable u) (hv : v =ᵐ[μ] u ∘ j)
    (hu : Integrable u ν ∧ (∫ x, u x ∂ν) = c) :
    Integrable v μ ∧ (∫ x, v x ∂μ) = c := by
  refine ⟨(h.integrable_comp_of_integrable hu.1).congr hv.symm,?_⟩
  rw [integral_congr_ae hv]
  refine Eq.trans ?_ hu.2
  calc
    _ = ∫ x, u x ∂Measure.map j μ :=
      (integral_map h.measurable.aemeasurable hm.aestronglyMeasurable).symm
    _ = _ := by rw [h.map_eq]

end Strichartz.Free.Collision
