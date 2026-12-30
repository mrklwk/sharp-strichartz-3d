module

public import Strichartz.TripleEvery
import all Strichartz.TripleEvery
public import Strichartz.SixInverse
import all Strichartz.SixInverse

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A planar inverse estimate for the tensor square replaces a separate
line inverse estimate when the best line overlap is at most 2/5. -/
open MeasureTheory
namespace Strichartz.Free.Decomposition
open Gauss Lens

private theorem seed_scalar {m z V : ℝ} (hm : 0 ≤ m) (hu : m ≤ 2/5)
    (hv : 3*m^2*(2/5*(1-m)-z)+3*(33/2)*m*z^2 ≤ V) :
    (6/5-(6/5+1/22)*(2/5))*m^2 ≤ V := by
  linarith only [hv,mul_nonneg hm (sq_nonneg (33*z-m)),
    mul_le_mul_of_nonneg_right hu (sq_nonneg m)]

theorem seed_lower {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
    (hp : d.BestLine a p) (hm : 1-d.miss p ≤ 2/5) :
    2228/10000 ≤ d.gap₁₀ + (32/25)*d.gap₆ := by
  obtain ⟨z,_,hv⟩ := d.triple_bound hp
  have hm₀ : 0 ≤ 1-d.miss p := by rw [miss,sub_sub_cancel]; positivity
  have h₆ := seed_scalar (z := z) (V := d.gap₆) hm₀ hm (by rw [sub_sub_cancel]; exact hv)
  let g := lineSquare (d.v (.inl ()))
  have hg : ‖g‖ = 1 := by rw [lineSquare_norm,d.line.norm_eq_one,one_mul]
  obtain ⟨_,G,hG,_,_,_,hi⟩ := Stability.planar_inverse hg
  have he : 1 - 4*(∫ z, ‖planeRep g z‖^4) = Stability.D g := by
    rw [Stability.deficit hg,(plane_projection.free_moment g).2]
    ring
  rw [he] at hi
  have hh := hi.trans (d.below_square hp hG)
  have hc : 1-d.gapG ≤ 269/250*(1-Stability.D g) := d.gaussian_ceiling
  linarith only [h₆,hh,hc,d.gapG_le,sq_nonneg (1-d.miss p)]

end Strichartz.Free.Decomposition
