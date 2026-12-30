module

public import Strichartz.ArcInputs
import all Strichartz.ArcInputs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The exact norm in dimension three after finite planar reduction

The computational and analytic inputs are separate. The first theorem
does not assume the result of any of the outstanding evaluations. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free
open Gauss Lens Variational SmoothMax Stability.Hermite

theorem sharp_alternative_after_table :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) ∨
    finiteTests = false ∨
    ∃ u : ℕ → H, Tendsto (fun n => J (u n)) atTop (𝓝 (value J)) ∧
      ∀ᶠ n in atTop, LateMaximum n (u n) ∧ ¬GaussianLevel (u n) ∧ ¬PlaneLarge (u n) ∧
        ∃ (ι : Type) (_ : Countable ι) (_ : Nonempty ι) (d : Decomposition (u n) ι),
          19/25 < d.first^2 ∧ d.t < 281/500 ∧ d.MixedLimit ∧ d.Refined ∧
          d.gap₆ < 13/125 ∧
          (29/200 ≤ 1-d.headPlane → d.gap₆ < 1/20 ∧
            (d.gap₆ < 143/5000 ∨ d.gap₁₀ < 69/2000)) ∧
          ∃ (a : ℂ) (p : LineH), d.BestLine a p ∧
            (39/250 ≤ d.miss p → 1/20 ≤ d.gap₁₀) := by
  by_cases ht : finiteTests = true
  · have he := no_exception_of_bool ht
    rcases sharp_alternative_after_six with h|h|⟨u,hu,h⟩
    · exact .inl h
    · exact (he h).elim
    refine .inr (.inr ⟨u,hu,?_⟩)
    filter_upwards [h] with n hn
    obtain ⟨hm,hg,hp,ι,hi,hn,d,ha,hb,hc,hr⟩ := hn
    obtain ⟨a,p,hw⟩ := d.best_line
    obtain ⟨hx,hy⟩ := d.gap_of_stable hm hc hr hp
      (fun hd => (Stability.head_or_exception d hd).resolve_right he)
    exact ⟨hm,hg,hp,ι,hi,hn,d,ha,hb,hc,hr,hx,hy,a,p,hw,fun hl => d.gap_big_miss hw hl he⟩
  exact .inr (.inl (Bool.eq_false_iff.mpr ht))

theorem sharp_constant_of_bounds (ht : finiteTests = true)
    (hv : SixthBounds) (hb : MixedBounds) (hw : MultiplierBound) (ha : TimeBounds) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_of_overlap (compact_after_six (no_exception_of_bool ht)
    (refined_of_bounds (no_exception_of_bool ht) hv hb hw ha))

theorem sharp_estimate_of_bounds (ht : finiteTests = true)
    (hv : SixthBounds) (hb : MixedBounds) (hw : MultiplierBound) (ha : TimeBounds)
    {f : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (hs : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate_of_polynomials polynomial_tests (compact_after_six (no_exception_of_bool ht)
    (refined_of_bounds (no_exception_of_bool ht) hv hb hw ha)) hu hs

end Strichartz.Free
