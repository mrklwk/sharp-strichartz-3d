module

public import Strichartz.PolarMoments
import all Strichartz.PolarMoments
public import Strichartz.MomentumIdentities
import all Strichartz.MomentumIdentities

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Sharp free Strichartz inequalities in dimensions one and two

The constants here multiply powers of the input norm. Explicit nonzero extremizers
belong to the inverse Fourier images of the Gaussian characters. -/
noncomputable section
open MeasureTheory Real Submodule
namespace Strichartz.Free
open Lens ProductL2 Collision

private theorem fixed_generator {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    [CompleteSpace J] {S : Set J} {u : J} (hu : u ∈ S) :
    projectOn S u = u :=
  starProjection_eq_self_iff.mpr ((span ℂ S).le_topologicalClosure (subset_span hu))

/-- The sharp fourth moment of the two-dimensional free evolution. -/
theorem plane_strichartz (p : PlaneH) :
    Integrable (fun z => ‖planeRep p z‖^4) ∧
    (∫ z, ‖planeRep p z‖^4) ≤ 1/4 * ‖p‖^4 := by
  obtain ⟨hi,he⟩ := plane_projection.free_moment p
  refine ⟨hi,he.trans_le (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _)
    (norm_starProjection_apply_le (span ℂ (pairSet (generators Plane₂))).topologicalClosure
      (tensor p p)) 2)
  rw [norm_tensor]
  exact le_of_eq (by ring)

/-- The sharp sixth moment of the one-dimensional free evolution. -/
theorem line_strichartz (p : LineH) :
    Integrable (fun z => ‖lineRep p z‖^6) ∧
    (∫ z, ‖lineRep p z‖^6) ≤ 1/(2*√3) * ‖p‖^6 := by
  obtain ⟨hi,he⟩ := line_projection.free_moment p
  refine ⟨hi,he.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _)
    (norm_starProjection_apply_le
      (span ℂ ((fun v => three v v v) '' generators ℝ)).topologicalClosure
      (three p p p)) 2)
  rw [three,norm_tensor,norm_tensor]
  exact le_of_eq (by ring)

theorem plane_strichartz_eq {p : PlaneH} (hp : p ∈ generators Plane₂) :
    (∫ z, ‖planeRep p z‖^4) = 1/4 * ‖p‖^4 := by
  have he : pairProj (generators Plane₂) p p = tensor p p :=
    fixed_generator (S := pairSet (generators Plane₂)) ⟨p,hp,rfl⟩
  rw [(plane_projection.free_moment p).2,he,norm_tensor]
  ring

theorem line_strichartz_eq {p : LineH} (hp : p ∈ generators ℝ) :
    (∫ z, ‖lineRep p z‖^6) = 1/(2*√3) * ‖p‖^6 := by
  have he : threeProj (generators ℝ) p p p = three p p p :=
    fixed_generator (S := (fun v => three v v v) '' generators ℝ) ⟨p,hp,rfl⟩
  rw [(line_projection.free_moment p).2,he,three,norm_tensor,norm_tensor]
  ring

theorem nonzero_generator (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ p ∈ generators E, p ≠ 0 := by
  obtain ⟨v,hv,he⟩ := gaussianChar_exists (0 : Spacetime E)
  refine ⟨(DimFlow.fourier E).symm v,⟨v,hv,rfl⟩,?_⟩
  intro h
  have hz : v = 0 := (DimFlow.fourier E).symm.injective (h.trans (map_zero _).symm)
  rw [hz] at he
  obtain ⟨x,hx,hzero⟩ := (he.and (Lp.coeFn_zero ℂ 2 (volume : Measure E))).exists
  have hne : gaussianChar (0 : Spacetime E) (momentum x) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (collisionWeight_pos _).ne') (Complex.exp_ne_zero _)
  exact hne (hx.symm.trans hzero)

theorem plane_strichartz_attained :
    ∃ p : PlaneH, p ≠ 0 ∧ (∫ z, ‖planeRep p z‖^4) = 1/4 * ‖p‖^4 := by
  obtain ⟨p,hp,hne⟩ := nonzero_generator Plane₂
  exact ⟨p,hne,plane_strichartz_eq hp⟩

theorem line_strichartz_attained :
    ∃ p : LineH, p ≠ 0 ∧ (∫ z, ‖lineRep p z‖^6) = 1/(2*√3) * ‖p‖^6 := by
  obtain ⟨p,hp,hne⟩ := nonzero_generator ℝ
  exact ⟨p,hne,line_strichartz_eq hp⟩


theorem plane_strichartz_least :
    IsLeast {C : ℝ | ∀ p : PlaneH, (∫ z, ‖planeRep p z‖^4) ≤ C * ‖p‖^4} (1/4) := by
  refine ⟨fun p => (plane_strichartz p).2,?_⟩
  intro C hC
  obtain ⟨p,hp,he⟩ := plane_strichartz_attained
  exact le_of_mul_le_mul_right (he.symm.trans_le (hC p)) (pow_pos (norm_pos_iff.mpr hp) 4)

theorem line_strichartz_least :
    IsLeast {C : ℝ | ∀ p : LineH, (∫ z, ‖lineRep p z‖^6) ≤ C * ‖p‖^6} (1/(2*√3)) := by
  refine ⟨fun p => (line_strichartz p).2,?_⟩
  intro C hC
  obtain ⟨p,hp,he⟩ := line_strichartz_attained
  exact le_of_mul_le_mul_right (he.symm.trans_le (hC p)) (pow_pos (norm_pos_iff.mpr hp) 6)

end Strichartz.Free
