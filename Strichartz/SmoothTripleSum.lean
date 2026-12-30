module

public import Strichartz.SmoothTriple
import all Strichartz.SmoothTriple
public import Strichartz.TripleProjection
import all Strichartz.TripleProjection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Summing the regularized line tests

The projection argument from DiagonalSpan and LineDiagonal is given here
with no assumptions on the original optimizer or its Schmidt expansion.
The weights may be any nonnegative summable family of total mass one
expressed as squares.
-/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Smooth
open ProductL2 Lens

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

private theorem triple_project_eq {S : Set J} {u v : J}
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

private theorem triple_project_pair {S : Set J} {u v : J} (h : projectOn S u = projectOn S v) :
    (⟪u,projectOn S v⟫_ℂ).re = ‖projectOn S v‖^2 := by
  let K := (span ℂ S).topologicalClosure
  have he : K.starProjection (projectOn S v) = projectOn S v :=
    starProjection_eq_self_iff.mpr (K.orthogonalProjectionOnto v).property
  have e := K.inner_starProjection_left_eq_right u (projectOn S v)
  change K.starProjection u = projectOn S v at h
  rw [h,he] at e
  rw [← e]
  exact (@InnerProductSpace.norm_sq_eq_re_inner ℂ J _ _ _ (projectOn S v)).symm

private theorem three_inner (a b c v w r : LineH) :
    ⟪three a b c,three v w r⟫_ℂ = ⟪a,v⟫_ℂ * (⟪b,w⟫_ℂ * ⟪c,r⟫_ℂ) := by
  rw [three,three,inner_tensor,inner_tensor]

private theorem three_cyclic (S : Set LineH) (v w r : LineH) :
    threeProj S v w r = threeProj S w r v := by
  apply triple_project_eq
  rintro _ ⟨u,_,rfl⟩
  rw [three_inner,three_inner]
  ring

private theorem three_exchange (S : Set LineH) (v w r : LineH) :
    threeProj S v w r = threeProj S w v r := by
  apply triple_project_eq
  rintro _ ⟨u,_,rfl⟩
  rw [three_inner,three_inner]
  ring

private theorem triple_real (x y : TripleH) :
    ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
  have h := norm_sub_sq (𝕜 := ℂ) x y
  change ‖x-y‖^2 = ‖x‖^2 - 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 at h
  linarith only [h,norm_sub_sq_real x y]

private theorem three_orth {κ : Type} {v : κ → LineH} (hv : Orthonormal ℂ v) :
    Orthonormal ℝ (fun t : κ × κ × κ => three (v t.1) (v t.2.1) (v t.2.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩
  rw [triple_real,three_inner]
  simp only [orthonormal_iff_ite.mp hv]
  by_cases a : i = i' <;> by_cases b : j = j' <;> by_cases c : k = k' <;>
    simp [a,b,c]

theorem three_symm {κ : Type} {v : κ → LineH} (S : Set LineH) (hv : Orthonormal ℂ v) :
    SymmetricTriples (fun t => three (v t.1) (v t.2.1) (v t.2.2))
      (fun i j k => threeProj S (v i) (v j) (v k)) := by
  refine ⟨three_orth hv,?_⟩
  intro i j k
  have h (a b c : κ) (he : threeProj S (v a) (v b) (v c) = threeProj S (v i) (v j) (v k)) :
      ⟪three (v a) (v b) (v c),threeProj S (v i) (v j) (v k)⟫_ℝ =
        ‖threeProj S (v i) (v j) (v k)‖^2 := by
    rw [triple_real]
    exact triple_project_pair he
  have h₁ := (three_cyclic S (v i) (v j) (v k)).symm
  have h₂ := three_cyclic S (v k) (v i) (v j)
  exact ⟨h i j k rfl,h j k i h₁,h k i j h₂,h j i k (three_exchange S _ _ _),
    h i k j ((three_exchange S _ _ _).trans h₂),
    h k j i ((three_exchange S _ _ _).trans h₁)⟩

variable {κ : Type} {v : κ → LineH} {a : κ → ℝ}

def tripleMass (v : κ → LineH) (a : κ → ℝ) (i j : κ) :=
  ∑' k, a k ^ 2 * ‖threeProj Set.univ (v i) (v j) (v k)‖^2

theorem tripleMass_sum (hv : Orthonormal ℂ v) (ha : HasSum (fun k => a k^2) 1)
    (i j : κ) :
    HasSum (fun k => a k ^ 2 * ‖threeProj Set.univ (v i) (v j) (v k)‖^2)
      (tripleMass v a i j) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) ha.summable
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  have h : ‖threeProj Set.univ (v i) (v j) (v k)‖ ≤ ‖three (v i) (v j) (v k)‖ :=
    norm_starProjection_apply_le _ _
  rw [three,norm_tensor,norm_tensor,hv.norm_eq_one,hv.norm_eq_one,hv.norm_eq_one,
    one_mul,one_mul] at h
  simpa using pow_le_pow_left₀ (norm_nonneg _) h 2

theorem tripleMass_moments (hv : Orthonormal ℂ v) (ha : HasSum (fun k => a k^2) 1) :
    TripleMoments (fun k => a k^2) (tripleMass v a) :=
  (three_symm Set.univ hv).toTripleMoments (tripleMass_sum hv ha)

theorem tripleMass_diag (hv : Orthonormal ℂ v) (ha : HasSum (fun k => a k^2) 1)
    (i : κ) : tripleMass v a i i ≤ (1+2*a i^2)/3 :=
  (tripleMass_moments hv ha).diagonal (fun _ => sq_nonneg _) ha i

theorem tripleMass_off (hv : Orthonormal ℂ v) (ha : HasSum (fun k => a k^2) 1)
    {i j : κ} (hij : i ≠ j) : tripleMass v a i j ≤ (1+a i^2+a j^2)/6 :=
  (tripleMass_moments hv ha).off_diagonal (fun _ => sq_nonneg _) ha hij

theorem tripleMass_two (hv : Orthonormal ℂ v) (ha : HasSum (fun k => a k^2) 1)
    {i j : κ} (hij : i ≠ j) :
    tripleMass v a i i + 2*tripleMass v a i j + tripleMass v a j j ≤ 1+a i^2+a j^2 :=
  (tripleMass_moments hv ha).two (fun _ => sq_nonneg _) ha hij

end Strichartz.Free.Smooth
