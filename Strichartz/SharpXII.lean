module

public import Strichartz.CostSpectral
import all Strichartz.CostSpectral
public import Strichartz.PlaneCases
import all Strichartz.PlaneCases

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Sharp Strichartz in three dimensions

The alternatives theorem has no unproved assumptions. The exact upper
bound still requires the spectral and Gaussian extraction arguments.
The component theorem states the hypotheses separately. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free
open Gauss Lens Variational SmoothMax

namespace Gauss
namespace PolynomialTest
open Tensor

def Counterexample :=
  ∃ (S : Finset R3) (z : R3 → ℂ) (N : ℕ), 5 ≤ N ∧
    Cancel S (fun x => (z x).re) ∧ Cancel S (fun x => (z x).im) ∧
    column S z ≤ 3/5 ∧ (2 < mass S z N ∧ mass S z N < 809/191) ∧
    mass S z N * (remainder (mass S z N) (second S z N))^2 < (172/1000*cubic S z N)^2 ∧
    ¬Expansion S z N ∧ ¬Rest S z N

theorem counterexample (h : ¬Tests) : Counterexample := by
  unfold Tests at h
  push Not at h
  obtain ⟨S,z,N,hn,hr,hi,hc,hm,he⟩ := h
  have h₅ : 5 ≤ N := by
    rcases hn.eq_or_lt with h₄|h₅
    · subst N
      exact (he.not_ge (four_valid S z hr hi hc).2).elim
    · exact h₅
  refine ⟨S,z,N,h₅,hr,hi,hc,hm,he,?_,?_⟩
  · intro ha
    have hp : 0 ≤ mass S z N := (by norm_num : (0:ℝ) ≤ 2).trans hm.1.le
    exact he.not_ge ((Spectral.blocks ha hp).valid hp hc).2
  · intro ht
    exact he.not_ge (test_after_four S z N hn hr hi hc (fourth_exact S z hr hi) ht).2

end PolynomialTest

def ProfileFailure (F : H) :=
  ExactFailure F ∨ (¬ PlaneLarge F ∧
    ∃ (ι : Type) (_ : Countable ι) (d : Decomposition F ι),
      19/25 < d.first^2 ∧ d.t < 281/500 ∧ 29/40 < d.headPlane ∧
      ((1-d.headPlane < 29/200 ∧ ¬ d.StablePlane) ∨
        (Nonempty ι ∧ d.MixedLimit ∧ d.Remaining)))

theorem profile_failure {F : H} {n : ℕ} (hm : LateMaximum n F) (hn : ¬Large F) :
    ProfileFailure F := by
  by_cases hp : PlaneLarge F
  · exact Or.inl (hp.failure hm hn)
  obtain ⟨ι,hi,⟨d⟩⟩ := decomposition hm.1.1
  obtain ⟨ha,hb⟩ := d.leader hm
  refine Or.inr ⟨hp,ι,hi,d,ha,hb,(d.late_concentration hm).2.2,?_⟩
  rcases d.stronger_cases hm hn hp with h|h
  · exact Or.inl h
  haveI := d.nonempty_of_remaining h
  exact Or.inr ⟨this,d.mixed_complete hm,h⟩

end Gauss

theorem sharp_alternatives :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) ∨
    PolynomialTest.Counterexample ∨
    ∃ u : ℕ → H, Tendsto (fun n => J (u n)) atTop (𝓝 (value J)) ∧
      ∀ᶠ n in atTop, LateMaximum n (u n) ∧ ¬Large (u n) ∧ ProfileFailure (u n) := by
  by_cases ht : PolynomialTest.Tests
  · by_cases ho : CompactOverlap
    · exact Or.inl (sharp_constant_of_polynomials ht ho)
    choose u hm hp using exists_optimal
    have hn : ∀ᶠ n in atTop, ¬Large (u n) :=
      not_frequently.mp (fun h => ho ⟨u,hm,h⟩)
    refine Or.inr (Or.inr ⟨u,(limits hm).2.2.2,?_⟩)
    filter_upwards [late_maxima hm hp,hn] with n ha hb
    exact ⟨ha,hb,profile_failure ha hb⟩
  · exact Or.inr (Or.inl (PolynomialTest.counterexample ht))

theorem sharp_constant_of_components
    (hm : PolynomialTest.Higher PolynomialTest.Expansion)
    (hl : LineIdentification) (hs : SignedEstimate)
    (hd : Stability.Data) (ht : Stability.Table) (he : ArcEstimate) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_of_polynomials (PolynomialTest.expansion_tests hm)
    (compact_from_components hl hs hd ht he)

end Strichartz.Free
