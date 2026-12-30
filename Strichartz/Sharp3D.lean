module

public import Strichartz.SharpGaussAlternative
import all Strichartz.SharpGaussAlternative
public import Strichartz.SharpGaussModel
import all Strichartz.SharpGaussModel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Three-dimensional sharp Strichartz problem

The two assertions at the end of this file are implications. The proof
of the upper bound requires KernelTests and CompactOverlap. The converse
in the equality characterization also requires AttainedOverlap.
See Gauss.sharp_or_obstruction for an unconditional disjunction.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free
open Gauss Lens Variational SmoothMax

theorem sharp_constant_of_tests (hk : KernelTests) (ho : CompactOverlap) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  Gauss.optimal_constant (kernel_tests_iff.mp hk) ho

theorem sharp_estimate_of_tests (hk : KernelTests) (ho : CompactOverlap)
    {f : H} {u : ℝ × R3 → ℂ} (hm : Measurable u)
    (hu : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) := by
  rw [eLpNorm_congr_ae (unique_version hm hu)]
  exact norm_of_exact (sharp_value (kernel_tests_iff.mp hk).finite ho) f

theorem sharp_three_of_tests (hk : KernelTests) (ho : CompactOverlap) (ha : AttainedOverlap)
    {f : H} (hf : f ≠ 0) {u : ℝ × R3 → ℂ} (hm : Measurable u)
    (hu : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    (∀ᵐ t ∂volume, Integrable (fun x => ‖u (t,x)‖^(10/3:ℝ))) ∧
    Integrable (fun t => ∫ x, ‖u (t,x)‖^(10/3:ℝ)) ∧
    (∫ t : ℝ, ∫ x : R3, ‖u (t,x)‖^(10/3:ℝ)) ≤
      (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ)*‖f‖^(10/3:ℝ) ∧
    ((∫ t : ℝ, ∫ x : R3, ‖u (t,x)‖^(10/3:ℝ)) =
      (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ)*‖f‖^(10/3:ℝ) ↔ ExponentialGaussian f) :=
  Gauss.sharp_three (kernel_tests_iff.mp hk).finite ho ha hf hm hu

end Strichartz.Free
