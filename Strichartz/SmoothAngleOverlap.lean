module

public import Strichartz.SmoothDirection
import all Strichartz.SmoothDirection
public import Strichartz.SchmidtFree
import all Strichartz.SchmidtFree

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Real overlaps of the original Schmidt directions

Regularization occurs after applying the Euler variation, so the real
pairing is exactly the unsmoothed Schmidt coefficient.
-/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)

theorem direction_pair (i : Unit ⊕ ι) :
    ⟪F,separatedInput (d.g i) (d.v i)⟫_ℝ = d.a i := by
  classical
  let g := separatedInput (d.g i) (d.v i)
  have hc : ⟪F,g⟫_ℂ = (d.a i:ℂ) := by
    have h := d.series
    unfold HasSum at h
    have ht := Filter.Tendsto.inner (𝕜 := ℂ) h (tendsto_const_nhds (x := g))
    have he (j : Unit ⊕ ι) :
        ⟪(d.a j:ℂ) • separatedInput (d.g j) (d.v j),g⟫_ℂ =
          if j = i then (d.a i:ℂ) else 0 := by
      unfold g
      rw [inner_smul_left,factor_inner,orthonormal_iff_ite.mp d.plane,orthonormal_iff_ite.mp d.line]
      by_cases hji : j = i <;> simp [hji]
    simp only [sum_inner,he] at ht
    exact tendsto_nhds_unique ht (hasSum_ite_eq i (d.a i:ℂ))
  change ⟪F,g⟫_ℝ = d.a i
  have h := norm_sub_sq (𝕜 := ℂ) F g
  rw [hc] at h
  change ‖F - g‖ ^ 2 = ‖F‖ ^ 2 - 2 * d.a i + ‖g‖ ^ 2 at h
  linarith only [h,norm_sub_sq_real F g]

end Strichartz.Free.Decomposition
