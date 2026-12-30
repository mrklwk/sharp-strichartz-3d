module

public import Strichartz.OscStrong
import all Strichartz.OscStrong

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Sharp Strichartz in dimension three

The signed projection and the entire two-particle coordinate change
are now unconditional. The norm implication displays the four remaining
inputs. The obstruction theorem requires none of them. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free
open Gauss Lens Variational SmoothMax

namespace Gauss

def PlaneFailure (F : H) :=
  ¬ PlaneLarge F ∧
    ∃ (ι : Type) (_ : Countable ι) (d : Decomposition F ι),
      19/25 < d.first^2 ∧ d.t < 281/500 ∧ 41/50 < d.headPlane ∧
      ((1-d.headPlane < 29/200 ∧ ¬ d.StablePlane) ∨
        (Nonempty ι ∧ d.MixedLimit ∧ d.Refined))

theorem plane_failure {F : H} {n : ℕ} (hm : LateMaximum n F) (hn : ¬Large F) :
    PlaneFailure F := by
  have hp : ¬PlaneLarge F := fun h => hn (h.large hm.1.1 hm.2.2.2.2)
  obtain ⟨ι,hi,⟨d⟩⟩ := decomposition hm.1.1
  obtain ⟨ha,hb⟩ := d.leader hm
  refine ⟨hp,ι,hi,d,ha,hb,?_⟩
  rcases d.stronger_cases hm hn hp with h|h
  · exact ⟨by linarith only [h.1],Or.inl h⟩
  haveI := d.nonempty_of_remaining h
  have hc := d.mixed_complete hm
  exact ⟨d.head_improved hm hc,Or.inr ⟨this,hc,d.refined hm hc h⟩⟩

theorem compact_of_three (hd : Stability.Data) (ht : Stability.Hermite.ExactInput)
    (he : RefinedArc) : CompactOverlap :=
  compact_of_range (range_of_finite Signed.finite_oscillator) hd
    (Stability.Hermite.table_of_exact_input Stability.Hermite.full_frames ht) he

end Gauss

theorem sharp_obstructions :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) ∨
    PolynomialTest.GridFailure ∨
    ∃ u : ℕ → H, Tendsto (fun n => J (u n)) atTop (𝓝 (value J)) ∧
      ∀ᶠ n in atTop, LateMaximum n (u n) ∧ ¬Large (u n) ∧ PlaneFailure (u n) := by
  rcases sharp_grid_alternatives with h|h|⟨u,ht,hu⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ⟨u,ht,?_⟩)
  filter_upwards [hu] with n h
  exact ⟨h.1,h.2.1,plane_failure h.1 h.2.1⟩

theorem sharp_constant_of_four
    (hm : PolynomialTest.FiniteTest) (hd : Stability.Data)
    (ht : Stability.Hermite.ExactInput) (he : RefinedArc) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_of_polynomials (PolynomialTest.tests_of_finite hm) (compact_of_three hd ht he)

theorem sharp_estimate_of_four
    (hm : PolynomialTest.FiniteTest) (hd : Stability.Data)
    (ht : Stability.Hermite.ExactInput) (he : RefinedArc)
    {f : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (hs : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate_of_polynomials (PolynomialTest.tests_of_finite hm)
    (compact_of_three hd ht he) hu hs

end Strichartz.Free
