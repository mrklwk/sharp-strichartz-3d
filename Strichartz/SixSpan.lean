module

public import Strichartz.StabilityData
import all Strichartz.StabilityData
public import Strichartz.BasisPairTensor
import all Strichartz.BasisPairTensor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Closed spans and tests used for the six-copy estimate. -/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Six
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def hull (S : Set E) := (span ℂ S).topologicalClosure

theorem closed (S : Set E) : IsClosed (hull S : Set E) :=
  (span ℂ S).isClosed_topologicalClosure

instance [CompleteSpace E] (S : Set E) : CompleteSpace (hull S) :=
  (closed S).completeSpace_coe

theorem generator {S : Set E} {x : E} (h : x ∈ S) : x ∈ hull S :=
  subset_closure (subset_span h : x ∈ span ℂ S)

theorem hull_le {S : Set E} {V : Submodule ℂ E} (hv : IsClosed (V : Set E))
    (h : ∀ x ∈ S, x ∈ V) : hull S ≤ V :=
  (span ℂ S).topologicalClosure_minimal (span_le.mpr h) hv

theorem hull_mono {S T : Set E} (h : S ⊆ T) : hull S ≤ hull T :=
  hull_le (closed _) (fun _ hx => generator (h hx))

theorem extend {S : Set E} {P : E → Prop} (hc : IsClosed {x | P x})
    (hm : ∀ x ∈ S, P x) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ (a : ℂ) x, P x → P (a • x))
    {x : E} (hx : x ∈ hull S) : P x := by
  refine closure_minimal (s := (span ℂ S : Set E)) ?_ hc hx
  intro z h
  exact Submodule.span_induction (p := fun x _ => P x) hm hz
    (fun x y _ _ => ha x y) (fun a x _ => hs a x) h

theorem against {S : Set E} {x : E} (h : ∀ y ∈ S, ⟪y,x⟫_ℂ = 0) :
    x ∈ (hull S)ᗮ := by
  apply (mem_orthogonal _ _).mpr
  intro z hz
  exact extend (P := fun y => ⟪y,x⟫_ℂ = 0) (isClosed_eq (by fun_prop) continuous_const)
    h (inner_zero_left _) (by intros; rw [inner_add_left]; simp_all)
    (by intros; rw [inner_smul_left]; simp_all) hz

variable [CompleteSpace E]
theorem project_eq {S : Set E} {x y : E} (h : ∀ z ∈ S, ⟪z,x⟫_ℂ = ⟪z,y⟫_ℂ) :
    (hull S).starProjection x = (hull S).starProjection y := by
  rw [← sub_eq_zero,← map_sub,starProjection_apply_eq_zero_iff]
  exact against (fun z hz => by rw [inner_sub_right,h z hz,sub_self])

theorem test_project {S : Set E} {x : E} (hx : x ∈ hull S) (y : E) :
    ⟪x,(hull S).starProjection y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hx]

theorem project_self (S : Set E) (x : E) :
    ⟪(hull S).starProjection x,x⟫_ℂ = (↑(‖(hull S).starProjection x‖^2) : ℂ) := by
  rw [← test_project (starProjection_apply_mem (hull S) x) x,inner_self_eq_norm_sq_to_K]
  simp

end Strichartz.Free.Stability.Six
