module

public import Strichartz.ProductL2
import all Strichartz.ProductL2

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Joint continuity of the tensor product -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Strichartz.ProductL2
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

theorem continuous_tensor (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] :
    Continuous (fun p : Lp ℂ 2 μ × Lp ℂ 2 ν => tensor p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  let F := fun p : Lp ℂ 2 μ × Lp ℂ 2 ν => tensor p.1 p.2
  have hh : Continuous (fun p => ‖F p - F q‖^2) := by
    simp only [F,norm_sub_sq (𝕜 := ℂ),norm_tensor,inner_tensor]
    fun_prop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (Real.continuous_sqrt.comp hh).continuousAt (x := q)
  simpa only [ContinuousAt,Function.comp_def,Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero] using ht

end Strichartz.ProductL2
