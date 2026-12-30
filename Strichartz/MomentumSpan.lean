module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import all Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import all Mathlib.MeasureTheory.Function.LpSpace.Complete

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The subspace of functions of the conserved quantities -/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Collision
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {ν : Measure Y} {J : X → Y} {S : Set (Lp ℂ 2 μ)}

def sub (S : Set (Lp ℂ 2 μ)) := (span ℂ S).topologicalClosure

instance closed (S : Set (Lp ℂ 2 μ)) : IsClosed (sub S : Set (Lp ℂ 2 μ)) :=
  (span ℂ S).isClosed_topologicalClosure

instance completeSub (S : Set (Lp ℂ 2 μ)) : CompleteSpace (sub S) :=
  (closed S).completeSpace_coe

def proj (S : Set (Lp ℂ 2 μ)) := (sub S).starProjection

structure Family (μ : Measure X) (J : X → Y) (S : Set (Lp ℂ 2 μ)) : Prop where
  factors : ∀ z ∈ S, ∃ F : Y → ℂ, Measurable F ∧ ∀ᵐ x ∂μ, z x = F (J x)
  total : ∀ {F : Y → ℂ}, Measurable F → ∀ {u : Lp ℂ 2 μ},
    (∀ᵐ x ∂μ, u x = F (J x)) → u ∈ sub S

theorem Family.representation (hs : Family μ J S) (h : MeasurePreserving J μ ν)
    (f : Lp ℂ 2 μ) : ∃ g : Lp ℂ 2 ν, ∀ᵐ x ∂μ, proj S f x = g (J x) := by
  let T : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ J h
  have hc : IsClosed (LinearMap.range T.toLinearMap : Set (Lp ℂ 2 μ)) :=
    T.isometry.isUniformInducing.isComplete_range.isClosed
  have hd : sub S ≤ LinearMap.range T.toLinearMap := by
    refine (span ℂ S).topologicalClosure_minimal (span_le.mpr ?_) hc
    intro z hz
    obtain ⟨F,hF,hz⟩ := hs.factors z hz
    have he : MemLp F 2 ν := by
      rw [← h.map_eq]
      exact (memLp_map_measure_iff hF.aestronglyMeasurable h.measurable.aemeasurable).mpr
        ((Lp.memLp z).ae_eq hz)
    refine ⟨he.toLp F,?_⟩
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ h).trans ?_
    filter_upwards [h.quasiMeasurePreserving.ae he.coeFn_toLp,hz] with x h₁ h₂
    exact h₁.trans h₂.symm
  have hu : proj S f ∈ sub S := ((sub S).orthogonalProjectionOnto f).property
  obtain ⟨g,hg⟩ := hd hu
  refine ⟨g,?_⟩
  rw [← hg]
  exact Lp.coeFn_compMeasurePreserving _ h

theorem Family.test (hs : Family μ J S) (f : Lp ℂ 2 μ) {φ : Y → ℂ}
    (hm : Measurable φ) (hi : MemLp (φ ∘ J) 2 μ) :
    (∫ x, φ (J x) * f x ∂μ) = ∫ x, φ (J x) * proj S f x ∂μ := by
  have hm' : MemLp (fun x => star (φ (J x))) 2 μ := hi.star
  let g := hm'.toLp _
  have hg : ∀ᵐ x ∂μ, g x = star (φ (J x)) := hm'.coeFn_toLp
  have eq : (sub S).starProjection g = g :=
    starProjection_eq_self_iff.mpr (hs.total (F := fun y => star (φ y)) (Complex.continuous_conj.measurable.comp hm) hg)
  have he (u : Lp ℂ 2 μ) : ⟪g,u⟫_ℂ = ∫ x, φ (J x) * u x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    simp [hx,RCLike.inner_apply,mul_comm]
  rw [← he,← he,proj,← inner_starProjection_left_eq_right,eq]

end Strichartz.Free.Collision
