module

public import Mathlib.Topology.Order.IntermediateValue
import all Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import all Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# A cubic with negative discriminant

If r is a positive root, the quadratic obtained by dividing by x − r
has nonnegative discriminant because its leading and constant terms
have opposite signs. Multiplying by r avoids division.
-/

namespace Strichartz.Cubic

theorem pos {a b c d x : ℝ} (ha : 0 < a) (hd : 0 < d) (hx : 0 ≤ x)
    (h : 0 < 4*a*c^3+27*a^2*d^2+18*a*b*c*d-4*b^3*d-b^2*c^2) :
    0 < a*x^3-b*x^2+c*x+d := by
  by_contra! hn
  let f (s : ℝ) := a*s^3-b*s^2+c*s+d
  have hf : Continuous f := by
    unfold f
    exact (((continuous_const.mul (continuous_id.pow 3)).sub
      (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul continuous_id)).add continuous_const
  have h₀ : 0 < f 0 := by simpa [f] using hd
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hx hf.continuousOn (show 0 ∈ Set.Icc (f x) (f 0)
    from ⟨hn, h₀.le⟩)
  have hp : 0 < r := hr.1.lt_of_ne (fun e => h₀.ne' (e.symm ▸ he))
  have hdisc :
      r*(4*a*c^3+27*a^2*d^2+18*a*b*c*d-4*b^3*d-b^2*c^2) =
      -(3*a*r^2-2*b*r+c)^2 * (r*(b-a*r)^2+4*a*d) := by
    unfold f at he
    rw [show d = -a*r^3+b*r^2-c*r by linarith only [he]]
    ring
  have hpos := mul_pos hp h
  rw [hdisc] at hpos
  exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

end Strichartz.Cubic
