module

public import Strichartz.SphNear
import all Strichartz.SphNear
public import Strichartz.SphAllMass
import all Strichartz.SphAllMass
public import Strichartz.SphPhase
import all Strichartz.SphPhase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Sharp Strichartz in dimension three

The degree-27 comparison and the unrestricted joint moment inequality
are proved. The remaining three hypotheses concern the extraction of a
Gaussian from a regularized maximizing sequence. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free
open Gauss Lens Variational SmoothMax

namespace Gauss

/-- The two moment estimates hold for every residual satisfying the variations. -/
theorem joint_bounds {g v : H} (hg : Gaussian g) (ht : TangentZero g v)
    (hc : Curvature g v) : Bounds g v :=
  all_mass_of_low PolynomialTest.low_tests hg ht hc

theorem complex_joint_bound {g v : H} (hg : Gaussian g) (ht : TangentZero g v)
    (hc : Curvature g v) :
    9/8*‖v‖*quad g v + 172/1000*‖∫ p, cubicField g v p‖ ≤
      ‖v‖*(4459/10000*‖v‖^2 + 86/1000*(3/5))*constant :=
  joint_phase hg ht hc (fun _ => joint_bounds hg)

theorem small_levels_of_gap (h : constant < value J) {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1)
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J))) :
    ∀ᶠ n in atTop, (∀ g, Gaussian g → ‖⟪u n,g⟫_ℂ‖^2 < 191/1000) ∧
      ∀ a p v, Width a p → ‖v‖ = 1 → ‖⟪u n,separatedInput p v⟫_ℂ‖^2 ≤ 639/1000 := by
  filter_upwards [near_eventually ht,ht.eventually (lt_mem_nhds h)] with n hd hn
  have hl : ¬(GaussianLevel (u n) ∨ PlaneLarge (u n)) :=
    fun ho => hn.not_ge (level_sharp (hu n) ho hd).1
  exact ⟨fun g hg => lt_of_not_ge fun he => hl (.inl ⟨g,hg,he⟩),
    fun a p v hp hv => le_of_not_gt fun he => hl (.inr ⟨a,p,v,hp,hv,he⟩)⟩

-- The naming linter needlessly unfolds the large finite-grid data.
set_option linter.constructorNameAsVariable false in
theorem no_grid_failure : ¬PolynomialTest.GridFailure := by
  rintro ⟨z,hr,hi,h⟩
  exact h.not_ge (PolynomialTest.finite_test z hr hi)

end Gauss

theorem sharp_plane_alternative :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) ∨
    ∃ u : ℕ → H, Tendsto (fun n => J (u n)) atTop (𝓝 (value J)) ∧
      ∀ᶠ n in atTop, LateMaximum n (u n) ∧ ¬GaussianLevel (u n) ∧ PlaneFailure (u n) := by
  by_cases h : value J = constant
  · exact Or.inl (best_of_exact h)
  choose u hm ho using exists_optimal
  have ht := (limits hm).2.2.2
  refine Or.inr ⟨u,ht,?_⟩
  have hg := small_levels_of_gap (lt_of_le_of_ne gaussian_le_value (Ne.symm h))
    (fun n => (hm n).1) ht
  filter_upwards [late_maxima hm ho,hg] with n hn h₁
  have hl : ¬ GaussianLevel (u n) := fun ⟨g,hg,he⟩ => (h₁.1 g hg).not_ge he
  exact ⟨hn,hl,plane_failure hn (fun ⟨g,hg,he⟩ => hl ⟨g,hg,he.le⟩)⟩

theorem sharp_constant_of_overlap (ho : CompactOverlap) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_of_polynomials polynomial_tests ho

theorem sharp_constant_of_three
    (hd : Stability.Data) (ht : Stability.Hermite.ExactInput) (he : RefinedArc) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_of_four PolynomialTest.finite_test hd ht he

theorem sharp_estimate_of_three
    (hd : Stability.Data) (ht : Stability.Hermite.ExactInput) (he : RefinedArc)
    {f : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (hs : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate_of_four PolynomialTest.finite_test hd ht he hu hs

end Strichartz.Free
