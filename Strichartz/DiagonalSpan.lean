module

public import Strichartz.PairProjection
import all Strichartz.PairProjection
public import Strichartz.FactorFlowIsometry
import all Strichartz.FactorFlowIsometry
public import Strichartz.TripleProjection
import all Strichartz.TripleProjection
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import all Mathlib.Analysis.InnerProductSpace.Projection.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Projections onto spans of equal-factor products -/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace
namespace Strichartz.Free
open ProductL2
variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

theorem projectOn_eq {S : Set J} {u v : J}
    (h : ∀ z ∈ S, ⟪z,u⟫_ℂ = ⟪z,v⟫_ℂ) : projectOn S u = projectOn S v := by
  rw [← sub_eq_zero, ← map_sub]
  unfold projectOn
  rw [starProjection_apply,← Submodule.coe_zero (p := (span ℂ S).topologicalClosure),Subtype.coe_inj,orthogonalProjectionOnto_eq_zero_iff,
    orthogonal_closure,mem_orthogonal]
  have hs : span ℂ S ≤ (ℂ ∙ (u-v))ᗮ := by
    apply span_le.mpr
    intro z hz
    rw [SetLike.mem_coe,mem_orthogonal_singleton_iff_inner_left,inner_sub_right,h z hz,sub_self]
  exact fun _ hz => mem_orthogonal_singleton_iff_inner_left.mp (hs hz)

theorem projectOn_pair {S : Set J} {u v : J} (h : projectOn S u = projectOn S v) :
    (⟪u,projectOn S v⟫_ℂ).re = ‖projectOn S v‖^2 := by
  let K := (span ℂ S).topologicalClosure
  have he : K.starProjection (projectOn S v) = projectOn S v :=
    starProjection_eq_self_iff.mpr (K.orthogonalProjectionOnto v).property
  have e := K.inner_starProjection_left_eq_right u (projectOn S v)
  change K.starProjection u = projectOn S v at h
  rw [h,he] at e
  rw [← e]
  exact (@InnerProductSpace.norm_sq_eq_re_inner ℂ J _ _ _ (projectOn S v)).symm

theorem projectOn_bound (S : Set J) (v : J) : ‖projectOn S v‖ ≤ ‖v‖ :=
  Submodule.norm_starProjection_apply_le _ _

end Strichartz.Free
