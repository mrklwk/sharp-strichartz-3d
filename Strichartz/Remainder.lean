module

public import Strichartz.Pair
import all Strichartz.Pair
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import all Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import all Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
import all Mathlib.Tactic.NormNum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The planar remainder for the three-dimensional Strichartz estimate

The bounds in this file concern the scalar and summation steps in the proof
of the leading Schmidt coefficient proposition. In particular the diagonal
estimate below applies to an arbitrary summable family, with no cutoff in
the index. The analytic purity and projection identities are hypotheses.
-/

namespace Strichartz

/-- The two scalar bounds after pairing a planar line with its perpendicular.
Here `s` and `b` are the top two squared singular values of the planar input. -/
theorem perpendicular_overlap_bound (s b : ℝ) :
    max ((s + b) / 2) (s * (1 - s) + b * s) ≤ (s^2 + b^2 + 1/2) / 2 := by
  apply max_le
  · nlinarith only [sq_nonneg (s - 1/2), sq_nonneg (b - 1/2)]
  · nlinarith only [sq_nonneg (s - b), sq_nonneg (s - 1/2)]

/-- Normalization of the tail gives the bound on its square sum and the
whole interval for the mixed moment. -/
theorem planar_weight_bounds {ι : Type*} {m u : ι → ℝ} {t x y : ℝ}
    (hm : ∀ i, 0 ≤ m i)
    (hs : HasSum m (t^2))
    (hsq : HasSum (fun i => (m i)^2) (y^2))
    (hmean : HasSum (fun i => m i * u i) (t^2 * x))
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1/2) (hy : 0 < y) :
    y ≤ t^2 ∧ 0 ≤ x ∧ x ≤ 1/2 := by
  have hyt : y ≤ t^2 := by
    apply (sq_le_sq₀ hy.le (sq_nonneg t)).mp
    rw [sq (t^2)]
    refine hasSum_le (fun i => ?_) hsq (hs.mul_right (t^2))
    rw [sq (m i)]
    exact mul_le_mul_of_nonneg_left (le_hasSum hs i (fun j _ => hm j)) (hm i)
  have hp := hy.trans_le hyt
  refine ⟨hyt, (mul_nonneg_iff_of_pos_left hp).mp ?_, le_of_mul_le_mul_left ?_ hp⟩
  · exact hasSum_le (fun i => mul_nonneg (hm i) (hu i).1) hasSum_zero hmean
  · exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (hu i).2 (hm i))
      hmean (hs.mul_right (1/2 : ℝ))

/-- The sum over all pairs controls the sum over the diagonal. The underlying
index type can be infinite. In the application `u i = X(g,gᵢ)`,
`X i j = X(gᵢ,gⱼ)`, and `T` is the planar remainder. -/
theorem planar_diagonal {ι : Type*} {m u : ι → ℝ} {X : ι → ι → ℝ}
    {t x y T : ℝ}
    (hm : ∀ i, 0 ≤ m i)
    (hs : HasSum m (t^2))
    (hsq : HasSum (fun i => (m i)^2) (y^2))
    (hmean : HasSum (fun i => m i * u i) (t^2 * x))
    (hfull : HasSum (fun p : ι × ι => m p.1 * m p.2 * X p.1 p.2) T)
    (hX : ∀ i j, 0 ≤ X i j)
    (hu : ∀ i, u i ≤ 1/2)
    (hpair : ∀ i, 2 * u i ≤ X i i + 1/2) :
    y^2/2 - 2*t^4*(1/2 - x) ≤ T := by
  have hlo := (hsq.mul_left (1/2 : ℝ)).sub
    (((hs.mul_left (1/2 : ℝ)).sub hmean).mul_left (2*t^2))
  have key : 1/2 * y^2 - 2*t^2 * (1/2 * t^2 - t^2*x) ≤ T := by
    refine hasSum_le_inj (fun i : ι => (i, i))
      (fun _ _ e => congrArg Prod.fst e) ?_ ?_ hlo hfull
    · intro p _
      exact mul_nonneg (mul_nonneg (hm p.1) (hm p.2)) (hX p.1 p.2)
    · intro i
      have hi : m i ≤ t^2 := le_hasSum hs i (fun j _ => hm j)
      have h₁ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (hm i))
        (sub_nonneg.mpr (hu i))
      have h₂ := mul_le_mul_of_nonneg_left (hpair i) (sq_nonneg (m i))
      change 1/2 * (m i)^2 - 2*t^2 * (1/2 * m i - m i * u i) ≤
        m i * m i * X i i
      nlinarith only [h₁, h₂]
  nlinarith only [key]

namespace SchmidtPair

variable {ℓ t x D y b z T : ℝ}

/-- The Cauchy–Schwarz estimate on the planar remainder supplies the
last scalar hypothesis used in the pair test. -/
theorem remainder_of_planar (hT : t^2*x + T ≤ z*y^2)
    (hcs : (t^2*x)^2 ≤ (1-D)*T) (hdrop : (1-D)*T ≤ T) :
    t^2*x + (t^2*x)^2 ≤ z*y^2 := by
  nlinarith only [hT, hcs, hdrop]

/-- It also suffices to test the planar quadratic form on the combination
of the tail density and the leading density with coefficient `-t² x`.
This avoids dividing by either diagonal entry. -/
theorem remainder_of_square (hT : t^2*x + T ≤ z*y^2) (hD : 0 ≤ D)
    (hform : ∀ c : ℝ, 0 ≤ T + 2*c*(t^2*x) + c^2*(1-D)) :
    t^2*x + (t^2*x)^2 ≤ z*y^2 := by
  nlinarith only [hT, hform (-(t^2*x)), mul_nonneg hD (sq_nonneg (t^2*x))]

/-- The nonnegative correction term is retained before dividing by `t²`. -/
theorem weak_deficit (h : SchmidtPair ℓ t x D y b z) :
    9/7*t^2*x + 2/7*(t^2*x)^2 ≤ D := by
  have hs := mul_le_mul_of_nonneg_right h.z_gt.le (sq_nonneg y)
  nlinarith only [h.D_eq, h.remainder, hs]

theorem x_bound (h : SchmidtPair ℓ t x D y b z) :
    x ≤ 7*D/(9*t^2) := by
  have hp : 0 < t^2 := h.y_pos.trans_le h.y_le
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 9) hp)).mpr
  nlinarith only [h.weak_deficit, sq_nonneg (t^2*x)]

/-- Under the hypothesis that the top Schmidt weight is at most 0.76,
the deficit dominates an affine function of the mixed moment `x`. -/
theorem deficit (h : SchmidtPair ℓ t x D y b z) (hl : ℓ ≤ 19/25) :
    1-D ≤ 1-42/31*t^2*x-11/31*t^4*(2*x/3-1/9) := by
  have hs := mul_le_mul_of_nonneg_right (h.z_strong hl).le (sq_nonneg y)
  have hq : 42/31*t^2*x + 11/31*(t^2*x)^2 ≤ D := by
    nlinarith only [h.D_eq, h.remainder, hs]
  nlinarith only [hq, sq_nonneg (t^2*x - t^2/3)]

/-- The other planar remainder estimate, valid for every leading weight. -/
theorem lower (h : SchmidtPair ℓ t x D y b z) (hT : t^2*x + T ≤ z*y^2)
    (hdiag : y^2/2 - 2*t^4*(1/2-x) ≤ T) :
    2*t^2*(1+t^2)*x - 3/2*t^4 ≤ D := by
  have hy : y^2 ≤ t^4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.y_le)
      (add_nonneg (sq_nonneg t) h.y_pos.le)]
  nlinarith only [h.D_eq, hT, hdiag, hy]

/-- The three simultaneous upper bounds used in the final comparisons. -/
theorem x_min (h : SchmidtPair ℓ t x D y b z) (hT : t^2*x + T ≤ z*y^2)
    (hdiag : y^2/2 - 2*t^4*(1/2-x) ≤ T) (hx : x ≤ 1/2) :
    x ≤ min (1/2) (min ((D + 3/2*t^4)/(2*t^2*(1+t^2))) (7*D/(9*t^2))) := by
  refine le_min hx (le_min ?_ h.x_bound)
  have hp : 0 < t^2 := h.y_pos.trans_le h.y_le
  have hd : 0 < 2*t^2*(1+t^2) :=
    mul_pos (mul_pos (by norm_num) hp) (add_pos zero_lt_one hp)
  apply (le_div_iff₀ hd).mpr
  nlinarith only [h.lower hT hdiag]

/-- A version requiring no a priori bound on the diagonal contribution
or on the size of `x`. -/
theorem bounds_of_tail {ι : Type*} {m u : ι → ℝ} {X : ι → ι → ℝ}
    (h : SchmidtPair ℓ t x D y b z) (hT : t^2*x + T ≤ z*y^2)
    (hm : ∀ i, 0 ≤ m i)
    (hs : HasSum m (t^2))
    (hsq : HasSum (fun i => (m i)^2) (y^2))
    (hmean : HasSum (fun i => m i * u i) (t^2 * x))
    (hfull : HasSum (fun p : ι × ι => m p.1 * m p.2 * X p.1 p.2) T)
    (hX : ∀ i j, 0 ≤ X i j)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1/2)
    (hpair : ∀ i, 2 * u i ≤ X i i + 1/2) :
    x ≤ min (1/2) (min ((D + 3/2*t^4)/(2*t^2*(1+t^2))) (7*D/(9*t^2))) := by
  have hx := (planar_weight_bounds hm hs hsq hmean hu h.y_pos).2.2
  have hd := planar_diagonal hm hs hsq hmean hfull hX (fun i => (hu i).2) hpair
  exact h.x_min hT hd hx

end SchmidtPair

end Strichartz
