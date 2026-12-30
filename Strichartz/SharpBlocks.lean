module

public import Strichartz.SharpXIX
import all Strichartz.SharpXIX
public import Strichartz.SeedFinish
import all Strichartz.SeedFinish
public import Strichartz.FourEvery
import all Strichartz.FourEvery

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Both projection estimates are proved for the actual leading line factor.
The inverse estimate needed at a regularized maximum follows from the
planar tensor square and the signed inequality with both deficits. -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Gauss Stability.Hermite

namespace Gauss
def VariationEstimates :=
  ∀ {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι)
    {a : ℂ} {p : LineH}, d.BestLine a p → 0 < d.miss p →
      3/4 < (1-d.miss p)^2 → d.VariationBound p

theorem refined_after_projections (ht : ¬Stability.Exception) (hb : VariationEstimates)
    (hw : MultiplierBound) (ha : TimeBounds) : RefinedArc := by
  intro n F ι hi hn d h _ hu hm hr
  by_contra! hbad
  obtain ⟨a,p,hp⟩ := d.best_line
  obtain ⟨_,hl,hv'⟩ := d.line_at_maximum h hm hr hbad.2 ht hp
  obtain ⟨hd',hb'⟩ := d.mixed_estimate hp hl.le (fun h₀ =>
    ⟨d.four_projection hp h₀,hb d hp h₀⟩)
  rcases hr.2.2.2 with ⟨hd,hl',_⟩|⟨hd,hl',_,hs'⟩
  · obtain ⟨hx,he⟩ := d.large_dichotomy h hm hd hl'.le hp hv' hb'
    exact he (hw d hp hd hl' hu hm hx)
  obtain ⟨b,g,hg,hs⟩ := d.best_plane_stable hd ht
  exact d.rectangle_excludes h hd hbad.2 hbad.1 hg.1 hs (d.miss_nonneg hp.1) hl.le hv' hd'
    (ha d hg hp hd hl' hu hm hs' hl)

end Gauss

theorem sharp_constant_after_projections (ht : finiteTests = true)
    (hb : VariationEstimates) (hw : MultiplierBound) (ha : TimeBounds) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_of_overlap (compact_after_six (no_exception_of_bool ht)
    (refined_after_projections (no_exception_of_bool ht) hb hw ha))

theorem sharp_estimate_after_projections (ht : finiteTests = true)
    (hb : VariationEstimates) (hw : MultiplierBound) (ha : TimeBounds)
    {f : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (hs : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate_of_polynomials polynomial_tests (compact_after_six (no_exception_of_bool ht)
    (refined_after_projections (no_exception_of_bool ht) hb hw ha)) hu hs

end Strichartz.Free
