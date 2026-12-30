module

public import Strichartz.SmoothExact
import all Strichartz.SmoothExact
public import Strichartz.SmoothSingletonSum
import all Strichartz.SmoothSingletonSum
public import Strichartz.SmoothUniform
import all Strichartz.SmoothUniform
public import Strichartz.PairHalf
import all Strichartz.PairHalf

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # An unconditional three-dimensional Strichartz estimate

Apply the one-term Euler test at an optimal splitting and take the limit
of the maxima. There is no hypothesis about attainment or about
convergence of the maximizing vectors.
-/
noncomputable section
open MeasureTheory Real Filter
namespace Strichartz.Free
open Lens Variational SmoothMax
namespace Decomposition
variable {F : H} {ι : Type} [Countable ι] (d : Decomposition F ι) {n : ℕ}

theorem compact_coefficient (hm : Maximizer J (A n) F) (ho : OptimalPlane F) :
    3*(4*√3*(π*oscValue (A n F))^3) ≤ 1+2*d.first^2 := by
  by_cases hc : 0 < oscValue (A n F)
  · obtain ⟨M,hs,hp⟩ := d.avgSum ho
    have hb : 4*√3*(π*oscValue (A n F))^3 ≤ (1+2*d.first^2)/3 := by
      refine Smooth.singleton_sum d.positive d.planeAvg_nonneg (by positivity)
        d.fourth hs hp (fun i => (d.exact_single hm hc i).trans ?_)
      have he : d.a i^2 ≤ d.first^2 :=
        pow_le_pow_left₀ (d.positive i).le (d.leading i) _
      exact mul_le_mul_of_nonneg_right (by linarith only [he]) (sq_nonneg _)
    linarith only [hb]
  · have he : oscValue (A n F) = 0 := le_antisymm (le_of_not_gt hc)
      (by rw [oscValue]; exact mul_nonneg Free.den_pos.le (div_nonneg (nonneg _) constant_pos.le))
    rw [he]
    nlinarith [sq_nonneg d.first]

theorem first_at_level (hm : Maximizer J (A n) F) (ho : OptimalPlane F)
    (hg : constant ≤ J (A n F)) : 543/1000 < d.first^2 := by
  linarith only [above_gaussian hg,d.compact_coefficient hm ho]

end Decomposition
namespace Variational

theorem value_cubic : 32*√3*(value J)^3 ≤ 1 := by
  choose f hm ho using exists_optimal
  refine cubic_limit hm fun n => ?_
  obtain ⟨ι,hi,⟨d⟩⟩ := decomposition (hm n).1
  letI : Countable ι := hi
  linarith only [d.compact_coefficient (hm n) (ho n),d.first_sq_le]

theorem free_estimate (g : H) : ‖sol g‖ ≤ (1/(32*√3))^(1/10:ℝ) * ‖g‖ :=
  norm_limit value_cubic g

theorem free_estimate_gaussian (g : H) :
    ‖sol g‖ ≤ (1037/1000:ℝ)*constant^(3/10:ℝ)*‖g‖ :=
  (free_estimate g).trans (mul_le_mul_of_nonneg_right compare_gaussian.le (norm_nonneg _))

end Variational
end Strichartz.Free
