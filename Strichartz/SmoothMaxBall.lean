module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import all Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.WeakDual
import all Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import all Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Complex.Basic
import all Mathlib.Analysis.Complex.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Compact images of the Hilbert unit ball

Riesz representation identifies the unit ball with a weak-star compact set.
The adjoint gives continuity of the induced operator in this topology.
Thus its image is norm closed, even before compactness of the operator is used.
-/
noncomputable section
open Set Metric InnerProductSpace
open scoped InnerProductSpace
namespace Strichartz.Free.SmoothMax
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private def riesz (x : V) : WeakDual ℂ V := StrongDual.toWeakDual (toDual ℂ V x)
private def vector (l : WeakDual ℂ V) : V := (toDual ℂ V).symm (WeakDual.toStrongDual l)

private theorem vector_riesz (x : V) : vector (riesz x) = x :=
  (toDual ℂ V).symm_apply_apply x

private theorem riesz_vector (l : WeakDual ℂ V) : riesz (vector l) = l := by
  unfold riesz vector
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem continuous_riesz : Continuous (riesz (V := V)) := by
  apply WeakDual.continuous_of_continuous_eval
  intro y
  change Continuous fun x : V => ⟪x,y⟫_ℂ
  exact continuous_id.inner continuous_const

private theorem continuous_image (S : V →L[ℂ] V) :
    Continuous (fun l : WeakDual ℂ V => riesz (S (vector l))) := by
  apply WeakDual.continuous_of_continuous_eval
  intro y
  change Continuous fun l : WeakDual ℂ V => ⟪S (vector l),y⟫_ℂ
  have he (l : WeakDual ℂ V) :
      ⟪S (vector l),y⟫_ℂ = l (ContinuousLinearMap.adjoint S y) := by
    rw [← S.adjoint_inner_right]
    change riesz (vector l) _ = _
    rw [riesz_vector]
  simp_rw [he]
  exact WeakDual.eval_continuous _

theorem closed_image_ball (S : V →L[ℂ] V) :
    IsClosed (S '' closedBall (0:V) 1) := by
  let D := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ V) 1
  have hd : IsCompact D := WeakDual.isCompact_closedBall _ _
  have he : S '' closedBall (0:V) 1 =
      riesz ⁻¹' ((fun l : WeakDual ℂ V => riesz (S (vector l))) '' D) := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨riesz v,?_,by simp only [vector_riesz]⟩
      change toDual ℂ V v ∈ closedBall (0 : StrongDual ℂ V) 1
      simpa only [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map] using hv
    · rintro ⟨l,hl,he⟩
      refine ⟨vector l,?_,?_⟩
      · change WeakDual.toStrongDual l ∈ closedBall (0 : StrongDual ℂ V) 1 at hl
        simpa only [vector,mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map] using hl
      · simpa only [vector_riesz] using congrArg vector he
  rw [he]
  exact (hd.image (continuous_image S)).isClosed.preimage continuous_riesz

theorem compact_image_ball (S : V →L[ℂ] V) (hS : IsCompactOperator S) :
    IsCompact (S '' closedBall (0:V) 1) := by
  rw [← (closed_image_ball S).closure_eq]
  exact IsCompactOperator.isCompact_closure_image_closedBall (f := S.toLinearMap) hS 1

end Strichartz.Free.SmoothMax
