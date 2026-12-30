module

public import Strichartz.SixExtraction
import all Strichartz.SixExtraction
public import Strichartz.SixInverse
import all Strichartz.SixInverse

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The sharp norm in dimension three

The six-copy bound, continuous frame and tangent estimate are proved.
Two inputs remain in the extraction argument. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free
open Gauss Lens Variational SmoothMax

/-- If the sharp norm fails, either there is a single planar counterexample
in the specified overlap range, or every sufficiently late term of a
maximizing sequence has the refined arc obstruction. -/
theorem sharp_alternative_after_six :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) ∨
    Stability.Exception ∨
    ∃ u : ℕ → H, Tendsto (fun n => J (u n)) atTop (𝓝 (value J)) ∧
      ∀ᶠ n in atTop, LateMaximum n (u n) ∧ ¬GaussianLevel (u n) ∧ ¬PlaneLarge (u n) ∧
        ∃ (ι : Type) (_ : Countable ι) (_ : Nonempty ι) (d : Decomposition (u n) ι),
          19/25 < d.first^2 ∧ d.t < 281/500 ∧ d.MixedLimit ∧ d.Refined := by
  rcases sharp_plane_alternative with h|⟨u,ht,hu⟩
  · exact Or.inl h
  by_cases he : Stability.Exception
  · exact .inr (.inl he)
  refine .inr (.inr ⟨u,ht,?_⟩)
  filter_upwards [hu] with n h
  obtain ⟨hm,hg,hp,ι,hi,d,ha,hb,_,hbad⟩ := h
  rcases hbad with ⟨hd,hs⟩|⟨hn,hc,hr⟩
  · exact ((Stability.head_or_exception d hd).elim hs he).elim
  exact ⟨hm,hg,hp,ι,hi,hn,d,ha,hb,hc,hr⟩

theorem sharp_constant_of_two
    (ht : Stability.Hermite.ExactInput) (he : RefinedArc) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_of_overlap (compact_of_two ht he)

theorem sharp_estimate_of_two
    (ht : Stability.Hermite.ExactInput) (he : RefinedArc)
    {f : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (hs : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate_of_polynomials polynomial_tests (compact_of_two ht he) hu hs

end Strichartz.Free
