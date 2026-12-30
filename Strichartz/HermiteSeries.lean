module

public import Strichartz.HermiteBound
import all Strichartz.HermiteBound

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Absolute convergence of the three weighted sums from the squared
coefficient mass alone. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset

theorem Row.xy (r : Row) (hr : r.check=true) (f : Index → ℂ)
    (hs : Summable (y f)) : Summable (fun i => r.x i*y f i) := by
  let c := (r.c:ℝ)/10^6
  have ha := hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional Index) (s:=box 104 104)
    (f:=fun i => (r.x i - c)*y f i) (fun i hi => by
      simp only [box,mem_product,mem_range] at hi
      rw [x,r.tail_read hr (by omega)]
      simp [c])
  exact (ha.summable.add (hs.mul_left c)).congr (by intro i; ring)

theorem Row.zy (r : Row) (hr : r.check=true) (f : Index → ℂ)
    (hs : Summable (y f)) : Summable (fun i => r.z i*y f i) := by
  have h : Summable (fun i => p (i.1+i.2) i.2*y f i) := by
    apply Summable.of_norm_bounded (hs.mul_left 2)
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (p_nn _ _) (y_nn f i))]
    apply mul_le_mul_of_nonneg_right _ (y_nn f i)
    rw [p,div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast Nat.choose_le_two_pow (i.1+i.2) i.2
  exact (((r.xy hr f hs).add ((hs.sub h).mul_left (((r.l:ℝ)/2)^2))).div_const
    ((1+(r.l:ℝ)/2)^2)).congr (by intro i; unfold z; ring)

theorem Row.xyxy (r : Row) (hr : r.check=true) (f : Index → ℂ)
    (hs : Summable (y f)) : Summable (r.pair f) := by
  have hx := (r.xy hr f hs).hasSum
  let w := fun u : ℝ => fun t : Index × Index =>
    weight r.l u (r.x t.1+r.x t.2)*y f t.1*y f t.2
  have hw (u : ℝ) : Summable (w u) := by
    have h := (((times hx hs.hasSum).add (times hs.hasSum hx)).mul_left u).sub
      ((times hs.hasSum hs.hasSum).mul_left (intercept r.l u))
    exact h.summable.congr (by intro i; unfold w weight; ring)
  apply Summable.of_norm_bounded (((hw r.lo).abs).add (hw r.hi).abs)
  intro i
  unfold pair envelope
  rw [Real.norm_eq_abs]
  unfold w
  rcases min_choice (weight r.l r.lo (r.x i.1+r.x i.2))
    (weight r.l r.hi (r.x i.1+r.x i.2)) with h|h
  · rw [h]; exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [h]; exact le_add_of_nonneg_left (abs_nonneg _)

end Strichartz.Free.Stability.Hermite
