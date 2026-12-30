module

public import Strichartz.SharpXII
import all Strichartz.SharpXII
public import Strichartz.ZonalFinish
import all Strichartz.ZonalFinish
public import Strichartz.ZonalFinite
import all Strichartz.ZonalFinite
public import Strichartz.ZonalRigidity
import all Strichartz.ZonalRigidity
public import Strichartz.ZonalArcImprove
import all Strichartz.ZonalArcImprove

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The fixed finite reduction

The sharp bound for the Gaussian cubic functional has no open inputs.
For the full operator norm the finite inequality and the extraction
argument are still hypotheses. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free
open Gauss Lens Variational SmoothMax

namespace Gauss
namespace PolynomialTest

theorem tests_of_finite (h : FiniteTest) : Tests :=
  tests_of_low (finite_iff_low.mp h)

open Zonal in
def GridFailure :=
  ∃ z : grid → ℂ, GridCancel (fun x => (z x).re) ∧ GridCancel (fun x => (z x).im) ∧
      (Cost.Data.bids.map (Cost.Bid.term
        (Cost.Data.vector (support 27) (raw grid (extendGrid z))))).sum <
        |cubic grid (extendGrid z) 27|

end PolynomialTest

def RefinedFailure (F : H) :=
  ExactFailure F ∨ (¬ PlaneLarge F ∧
    ∃ (ι : Type) (_ : Countable ι) (d : Decomposition F ι),
      19/25 < d.first^2 ∧ d.t < 281/500 ∧ 41/50 < d.headPlane ∧
      ((1-d.headPlane < 29/200 ∧ ¬ d.StablePlane) ∨
        (Nonempty ι ∧ d.MixedLimit ∧ d.Refined)))

theorem refined_failure {F : H} {n : ℕ} (hm : LateMaximum n F) (hn : ¬Large F) :
    RefinedFailure F := by
  by_cases hp : PlaneLarge F
  · exact Or.inl (hp.failure hm hn)
  obtain ⟨ι,hi,⟨d⟩⟩ := decomposition hm.1.1
  obtain ⟨ha,hb⟩ := d.leader hm
  refine Or.inr ⟨hp,ι,hi,d,ha,hb,?_⟩
  rcases d.stronger_cases hm hn hp with h|h
  · exact ⟨by linarith only [h.1],Or.inl h⟩
  haveI := d.nonempty_of_remaining h
  have hc := d.mixed_complete hm
  exact ⟨d.head_improved hm hc,Or.inr ⟨this,hc,d.refined hm hc h⟩⟩

end Gauss

theorem sharp_grid_alternatives :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) ∨
    PolynomialTest.GridFailure ∨
    ∃ u : ℕ → H, Tendsto (fun n => J (u n)) atTop (𝓝 (value J)) ∧
      ∀ᶠ n in atTop, LateMaximum n (u n) ∧ ¬Large (u n) ∧ RefinedFailure (u n) := by
  by_cases ht : PolynomialTest.FiniteTest
  · by_cases ho : CompactOverlap
    · exact Or.inl (sharp_constant_of_polynomials (PolynomialTest.tests_of_finite ht) ho)
    choose u hm hp using exists_optimal
    have hn : ∀ᶠ n in atTop, ¬Large (u n) :=
      not_frequently.mp (fun h => ho ⟨u,hm,h⟩)
    refine Or.inr (Or.inr ⟨u,(limits hm).2.2.2,?_⟩)
    filter_upwards [late_maxima hm hp,hn] with n ha hb
    exact ⟨ha,hb,refined_failure ha hb⟩
  · exact Or.inr (Or.inl (PolynomialTest.finite_counterexample ht))

theorem sharp_constant_of_grid
    (hm : PolynomialTest.FiniteTest)
    (hl : LineIdentification) (hs : SignedEstimate)
    (hd : Stability.Data) (ht : Stability.Table) (he : RefinedArc) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_of_polynomials (PolynomialTest.tests_of_finite hm)
    (compact_from_refined hl hs hd ht he)

end Strichartz.Free
