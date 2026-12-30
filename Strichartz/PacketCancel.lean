module

public import Strichartz.PacketCancelWeights
import all Strichartz.PacketCancelWeights
public import Strichartz.SharpGaussKernel
import all Strichartz.SharpGaussKernel
public import Strichartz.SharpGaussResidual
import all Strichartz.SharpGaussResidual

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Tangent constraints in packet coordinates

All three cancellations hold for arbitrary dilation, modulation, translation
and free time. No density argument is used in this finite-dimensional step.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
open PacketCancel

variable {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)
  (S : Finset R3) (d : R3 → ℂ)

include hγ in
theorem packet_expansion :
    expansion ha b p q γ (packetSum ha b p q γ S d) S d := by
  intro z u
  rw [moment_zero,packetSum,sum_inner]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [inner_smul_left,wave_inner ha b p _ _ hγ]
  rfl

include hγ in
theorem packet_cancel_conj
    (h : TangentZero (wave ha b p q γ) (packetSum ha b p q γ S d)) :
    (∑ r ∈ S, conj (weight d r)) = 0 ∧
    (∀ x : R3, ∑ r ∈ S, conj (weight d r) * ↑⟪r,x⟫_ℝ = 0) ∧
    (∑ r ∈ S, conj (weight d r) * (↑‖r‖:ℂ)^2) = 0 := by
  let v := packetSum ha b p q γ S d
  let g := wave ha b p q γ
  have hz (u : R3) : moment v g u 0 = 0 := by
    simpa only [moment,v,g,stat,pow_zero] using h.1
  have hl (u : R3) : moment v g u 1 = 0 := by
    simpa only [moment,v,g,stat,Complex.ofReal_zero,zero_mul,zero_add,add_zero,
      ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,innerSL_apply_apply]
        using h.2 0 (innerSL ℝ u)
  have ht : (∫ x, ⟪v x,g x⟫_ℂ * (↑‖x‖:ℂ)^2) = 0 := by
    simpa [stat,v,g] using h.2 1 0
  have he := packet_expansion ha b p q hγ S d
  refine ⟨PacketCancel.mass ha b p q v S d he hz,?_,PacketCancel.trace ha b p q hγ v S d he hz hl ht⟩
  intro x
  simpa only [real_inner_comm x] using PacketCancel.first ha b p q hγ v S d he hz hl x

include hγ in
theorem packet_cancel
    (h : TangentZero (wave ha b p q γ) (packetSum ha b p q γ S d)) :
    (∑ r ∈ S, d r * ↑(Real.exp (-‖r‖^2/4))) = 0 ∧
    (∀ x : R3, ∑ r ∈ S, d r * ↑(Real.exp (-‖r‖^2/4)) * ↑⟪r,x⟫_ℝ = 0) ∧
    (∑ r ∈ S, d r * ↑(Real.exp (-‖r‖^2/4)) * (↑‖r‖:ℂ)^2) = 0 := by
  obtain ⟨hz,hl,ht⟩ := packet_cancel_conj ha b p q hγ S d h
  refine ⟨?_,?_,?_⟩
  · simpa [weight] using congrArg (starRingEnd ℂ) hz
  · intro x
    simpa [weight] using congrArg (starRingEnd ℂ) (hl x)
  · simpa [weight] using congrArg (starRingEnd ℂ) ht

end Strichartz.Free.Gauss
