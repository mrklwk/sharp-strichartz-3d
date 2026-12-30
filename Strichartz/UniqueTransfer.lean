module

public import Strichartz.UniqueGram
import all Strichartz.UniqueGram
public import Strichartz.MomentumSpan
import all Strichartz.MomentumSpan

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Polarization of the projected Gram correspondence -/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Collision

variable {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : α → H} {D : Set α}

theorem matched_inner (hg : ∀ i ∈ D, Matched D A B (A i) (B i))
    {x y z w : H} (h : Matched D A B x y) (k : Matched D A B z w)
    (hx : x ∈ (span ℂ (A '' D)).topologicalClosure)
    (hy : y ∈ (span ℂ (B '' D)).topologicalClosure)
    (hz : z ∈ (span ℂ (A '' D)).topologicalClosure)
    (hw : w ∈ (span ℂ (B '' D)).topologicalClosure) :
    ⟪x,z⟫_ℂ = ⟪y,w⟫_ℂ := by
  let S := (span ℂ (A '' D)).topologicalClosure
  let T := (span ℂ (B '' D)).topologicalClosure
  have ha : ‖x+z‖ = ‖y+w‖ :=
    matched_norm hg (fun i hi => by rw [inner_add_right,inner_add_right,h i hi,k i hi])
      (S.add_mem hx hz) (T.add_mem hy hw)
  have hs : ‖x-z‖ = ‖y-w‖ :=
    matched_norm hg (fun i hi => by rw [inner_sub_right,inner_sub_right,h i hi,k i hi])
      (S.sub_mem hx hz) (T.sub_mem hy hw)
  have hia (c : ℂ) : ‖x+c • z‖ = ‖y+c • w‖ := by
    refine matched_norm hg ?_ (S.add_mem hx (S.smul_mem c hz)) (T.add_mem hy (T.smul_mem c hw))
    intro i hi
    rw [inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,h i hi,k i hi]
  have his (c : ℂ) : ‖x-c • z‖ = ‖y-c • w‖ := by
    refine matched_norm hg ?_ (S.sub_mem hx (S.smul_mem c hz)) (T.sub_mem hy (T.smul_mem c hw))
    intro i hi
    rw [inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right,h i hi,k i hi]
  rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four y w,ha,hs,hia,his]

section Lp
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {A B : α → Lp ℂ 2 μ}

theorem Matched.projections {x y : Lp ℂ 2 μ} (h : Matched D A B x y) :
    Matched D A B (proj (A '' D) x) (proj (B '' D) y) := by
  intro i hi
  have hA : A i ∈ sub (A '' D) :=
    (span ℂ (A '' D)).le_topologicalClosure (subset_span ⟨i,hi,rfl⟩)
  have hB : B i ∈ sub (B '' D) :=
    (span ℂ (B '' D)).le_topologicalClosure (subset_span ⟨i,hi,rfl⟩)
  rw [proj,proj,← inner_starProjection_left_eq_right,← inner_starProjection_left_eq_right _ _ y,
      starProjection_eq_self_iff.mpr hA,starProjection_eq_self_iff.mpr hB]
  exact h i hi

theorem projection_gram (hg : ∀ i ∈ D, Matched D A B (A i) (B i))
    {x y z w : Lp ℂ 2 μ} (h : Matched D A B x y) (k : Matched D A B z w) :
    ⟪proj (A '' D) x,proj (A '' D) z⟫_ℂ = ⟪proj (B '' D) y,proj (B '' D) w⟫_ℂ :=
  matched_inner hg h.projections k.projections
    ((sub _).orthogonalProjectionOnto x).property ((sub _).orthogonalProjectionOnto y).property
    ((sub _).orthogonalProjectionOnto z).property ((sub _).orthogonalProjectionOnto w).property

end Lp
end Strichartz.Free.Collision
