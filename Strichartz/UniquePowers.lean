module

public import Strichartz.UniqueSpan
import all Strichartz.UniqueSpan
public import Strichartz.UniqueTensors
import all Strichartz.UniqueTensors

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Every square-integrable function of total momentum and energy
is in the corresponding closed span of diagonal tensors. -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open ProductL2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem mem_gaussianPair {F : Spacetime E → ℂ} (hF : Measurable F)
    {u : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E))}
    (hu : ∀ᵐ x ∂(volume.prod volume), u x = F (pairMomentum x)) :
    u ∈ (Submodule.span ℂ (gaussianPair E)).topologicalClosure := by
  refine mem_collision_span continuous_pairMomentum.measurable
    continuous_collisionWeight.measurable collisionWeight_pos ?_ hF hu
  intro b
  obtain ⟨v,hv,he⟩ := gaussianChar_exists b
  exact ⟨tensor v v,⟨v,hv,rfl⟩,gaussian_pair_tensor he⟩

theorem mem_gaussianTriple {F : Spacetime E → ℂ} (hF : Measurable F)
    {u : Lp ℂ 2 ((volume : Measure E).prod
      ((volume : Measure E).prod (volume : Measure E)))}
    (hu : ∀ᵐ x ∂(volume.prod (volume.prod volume)), u x = F (tripleMomentum x)) :
    u ∈ (Submodule.span ℂ (gaussianTriple E)).topologicalClosure := by
  refine mem_collision_span continuous_tripleMomentum.measurable
    continuous_collisionWeight.measurable collisionWeight_pos ?_ hF hu
  intro b
  obtain ⟨v,hv,he⟩ := gaussianChar_exists b
  exact ⟨tensor v (tensor v v),⟨v,hv,rfl⟩,gaussian_triple_tensor he⟩

end Strichartz.Free
