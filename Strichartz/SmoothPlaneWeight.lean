module

public import Strichartz.SmoothCircle
import all Strichartz.SmoothCircle
public import Strichartz.SmoothPlane
import all Strichartz.SmoothPlane
public import Strichartz.SmoothSection
import all Strichartz.SmoothSection
public import Strichartz.SmoothAngleDefs
import all Strichartz.SmoothAngleDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Planar test masses and their sum at a maximizing rotation -/
noncomputable section
open MeasureTheory Real Submodule
namespace Strichartz.Free.Decomposition
open Lens Smooth Collision ProductL2
variable {F : H} {ι : Type} (d : Decomposition F ι)

def planeAvg (i : Unit ⊕ ι) : ℝ := ∑' j, d.a j^2 * d.X i j

theorem planeAvg_nonneg (i : Unit ⊕ ι) : 0 ≤ d.planeAvg i :=
  tsum_nonneg fun j => mul_nonneg (sq_nonneg _) (d.X_nonneg i j)

theorem X_le (i j : Unit ⊕ ι) : d.X i j ≤ 1 := by
  have he : d.X i j = ‖pairProj (Collision.generators Plane₂) (d.g i) (d.g j)‖^2 :=
    (plane_projection _ _).2
  rw [he]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _)
    (norm_starProjection_apply_le (span ℂ (pairSet (Collision.generators Plane₂))).topologicalClosure
      (tensor (d.g i) (d.g j))) 2)
  rw [norm_tensor,d.plane.norm_eq_one,d.plane.norm_eq_one,one_mul,one_pow]

theorem planeAvg_sum (i : Unit ⊕ ι) :
    HasSum (fun j => d.a j^2*d.X i j) (d.planeAvg i) :=
  (Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (d.X_nonneg i j))
    (fun j => mul_le_of_le_one_right (sq_nonneg _) (d.X_le i j)) d.mass.summable).hasSum

theorem avgSum (ho : OptimalPlane F) :
    ∃ M, HasSum (fun i => d.a i^2*d.planeAvg i) M ∧ M ≤ Free.purity F := by
  have hx := d.exchange_identity plane_projection exchange_projection
  have h := d.circleSummable_of_identity ho hx
  refine ⟨_,?_,d.circleBound_of_identity ho hx⟩
  refine h.hasSum.prod_fiberwise fun i => ?_
  simpa only [mul_assoc] using (d.planeAvg_sum i).mul_left (d.a i^2)

theorem smooth_plane_weight [Countable ι] {R : ℝ × Lens.Space → ℂ} {n : ℕ}
    (hR : Measurable R)
    (hF : ∀ᵐ θ ∂angle, Integrable (fun p => ‖R (θ,p)‖^2)
      ((volume : Measure Plane).prod (volume : Measure ℝ)))
    (hP : ∀ᵐ θ ∂angle, ∀ᵐ x ∂(volume : Measure Plane), (∫ y, ‖R (θ,x,y)‖^2) ≤
      ∑' j, d.a j^2 * ‖planeOsc (approx Plane₂ n (d.g j)) θ x‖^2)
    (i : Unit ⊕ ι) :
    Integrable (fun z => ‖R z‖^2 * ‖planeOsc (approx Plane₂ n (d.g i)) z.1 z.2.1‖^2) oscMeasure ∧
    (∫ z, ‖R z‖^2 * ‖planeOsc (approx Plane₂ n (d.g i)) z.1 z.2.1‖^2 ∂oscMeasure) ≤
      d.planeAvg i / (2*π) := by
  let p := fun j => approx Plane₂ n (d.g j)
  have hp (j) : (∫ z, fourthField (p i) (p j) z ∂angle.prod volume) ≤ d.X i j := by
    have he : d.X i j = ‖pairProj (Collision.generators Plane₂) (d.g i) (d.g j)‖^2 :=
      (plane_projection _ _).2
    rw [(plane_projection _ _).2,he]
    exact pow_le_pow_left₀ (norm_nonneg _) (approx_pair_le n _ _) _
  let ψ := fun z : ℝ × Plane => Space.plane (planeOsc (p i) z.1) z.2
  have hψ : Measurable ψ :=
    measurable_const.mul ((planeOsc_measurable _).norm.pow_const (2:ℕ))
  have hm := Space.integrate_section_le (modes := fun j => planeOsc (p j))
    (w := fun j => d.a j^2) (b := d.X i) hψ (fun z => by unfold ψ Space.plane; positivity)
    hR hF (fun _ => sq_nonneg _) hP (fun j => (plane_projection (p i) (p j)).1)
    hp (d.planeAvg_sum i)
  have he : (fun z => ‖R z‖^2 * ‖planeOsc (approx Plane₂ n (d.g i)) z.1 z.2.1‖^2) =
      fun z => (2*π)⁻¹ * (ψ (z.1,z.2.1) * ‖R z‖^2) := by
    funext z
    unfold ψ Space.plane p
    field_simp
  rw [he,integral_const_mul,div_eq_inv_mul]
  exact ⟨hm.1.const_mul _,mul_le_mul_of_nonneg_left hm.2 (by positivity)⟩

end Strichartz.Free.Decomposition
