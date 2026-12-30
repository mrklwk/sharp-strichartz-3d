module

public import Strichartz.ProductL2
import all Strichartz.ProductL2
public import Strichartz.UniqueMomentum
import all Strichartz.UniqueMomentum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Tensor powers at common Gaussian parameters -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open ProductL2

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gaussianPair := (fun v : Lp ℂ 2 (volume : Measure E) => tensor v v) '' gaussianSet E
def gaussianTriple := (fun v : Lp ℂ 2 (volume : Measure E) => tensor v (tensor v v)) '' gaussianSet E

variable {E}

theorem gaussian_pair_tensor {v : Lp ℂ 2 (volume : Measure E)} {b : Spacetime E}
    (hv : ∀ᵐ x ∂volume, v x = gaussianChar b (momentum x)) :
    ∀ᵐ x ∂(volume.prod volume), tensor v v x = gaussianChar b (pairMomentum x) := by
  filter_upwards [tensor_ae v v,Measure.quasiMeasurePreserving_fst.ae hv,
    Measure.quasiMeasurePreserving_snd.ae hv] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,pairMomentum,gaussianChar_add]

theorem gaussian_triple_tensor {v : Lp ℂ 2 (volume : Measure E)} {b : Spacetime E}
    (hv : ∀ᵐ x ∂volume, v x = gaussianChar b (momentum x)) :
    ∀ᵐ x ∂(volume.prod (volume.prod volume)),
      tensor v (tensor v v) x = gaussianChar b (tripleMomentum x) := by
  filter_upwards [tensor_ae v (tensor v v),Measure.quasiMeasurePreserving_fst.ae hv,
    Measure.quasiMeasurePreserving_snd.ae (gaussian_pair_tensor hv)] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,tripleMomentum,gaussianChar_add]

theorem gaussianPair_factored {z} (hz : z ∈ gaussianPair E) :
    ∃ F : Spacetime E → ℂ, Measurable F ∧
      ∀ᵐ x ∂(volume.prod volume), z x = F (pairMomentum x) := by
  obtain ⟨v,⟨b,hv⟩,rfl⟩ := hz
  exact ⟨gaussianChar b,(continuous_gaussianChar b).measurable,gaussian_pair_tensor hv⟩

theorem gaussianTriple_factored {z} (hz : z ∈ gaussianTriple E) :
    ∃ F : Spacetime E → ℂ, Measurable F ∧
      ∀ᵐ x ∂(volume.prod (volume.prod volume)), z x = F (tripleMomentum x) := by
  obtain ⟨v,⟨b,hv⟩,rfl⟩ := hz
  exact ⟨gaussianChar b,(continuous_gaussianChar b).measurable,gaussian_triple_tensor hv⟩

end Strichartz.Free
