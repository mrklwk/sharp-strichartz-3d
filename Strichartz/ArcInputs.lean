module

public import Strichartz.LineMixed
import all Strichartz.LineMixed
public import Strichartz.PlanarFinal
import all Strichartz.PlanarFinal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Analytic hypotheses used by the last extraction step. None is a
claim about the sharp three-dimensional constant. -/
noncomputable section
namespace Strichartz.Free
open Gauss LineScalar

namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)

def TripleBound (p : LineH) :=
  let u := d.miss p
  ∃ z : ℝ, z ≤ (2/5-2/9)*u ∧
    3*(1-u)^2*(2/5*u-z)+3*(33/2)*(1-u)*z^2 ≤ d.gap₆

/-- The initial line overlap and the three-coordinate projection. -/
def SixthInput (p : LineH) :=
  2/5 ≤ 1-d.miss p ∧ d.TripleBound p

def MixedInput (p : LineH) :=
  0 < d.miss p → d.FourProjection p ∧
    (3/4 < (1-d.miss p)^2 → d.VariationBound p)

theorem sixth_estimate {a : ℂ} {p : LineH} (hp : d.BestLine a p)
    (hl : d.gap₆ < 13/125) (hi : d.SixthInput p) :
    d.miss p < 39/250 ∧ 2*d.miss p/3 ≤ d.gap₆ := by
  obtain ⟨hm,z,hz,hv⟩ := hi
  exact LineScalar.small (d.miss_nonneg hp.1) hm hz hv hl

theorem mixed_estimate {a : ℂ} {p : LineH} (hp : d.BestLine a p)
    (hu : d.miss p ≤ 39/250) (hi : d.MixedInput p) :
    23/50*d.miss p ≤ d.gapG ∧ d.LineLevels p := by
  have hh := d.mixed_curve hp hu (fun h => (hi h).1) (fun h => (hi h).2)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh
  refine ⟨h₁,d.line_levels ?_⟩
  have he := h₂.trans d.gapG_le
  unfold LineScalar.b at he
  convert he using 1
  congr 1
  · ring
  congr 1 <;> ring

end Decomposition
namespace Gauss
def SixthBounds :=
  ∀ {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι)
    {a : ℂ} {p : LineH}, d.BestLine a p → d.gap₆ < 13/125 → d.SixthInput p

def MixedBounds :=
  ∀ {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι)
    {a : ℂ} {p : LineH}, d.BestLine a p → d.miss p < 39/250 → d.MixedInput p

def MultiplierBound :=
  ∀ {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι)
    {a : ℂ} {p : LineH}, d.BestLine a p → 29/200 ≤ 1-d.headPlane →
      17/50 < d.t → d.t < 281/500 → d.MixedLimit → d.miss p < 41/1000 → d.Multiplier p

def TimeBounds :=
  ∀ {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι)
    {a b : ℂ} {g : PlaneH} {p : LineH}, d.BestPlane b g → d.BestLine a p →
      1-d.headPlane < 29/200 → 59/200 < d.t → d.t < 281/500 →
      d.MixedLimit → d.Separated → d.miss p < 39/250 → d.Rectangle g (d.miss p)

theorem refined_of_bounds (ht : ¬Stability.Exception) (hv : SixthBounds) (hb : MixedBounds)
    (hw : MultiplierBound) (ha : TimeBounds) : RefinedArc := by
  intro n F ι hi hn d h _ hu hm hr
  by_contra! hbad
  have hs := fun hd => (Stability.head_or_exception d hd).resolve_right ht
  have hg := (d.gap_of_stable h hm hr hbad.2 hs).1
  obtain ⟨a,p,hp⟩ := d.best_line
  obtain ⟨hl,hv'⟩ := d.sixth_estimate hp hg (hv d hp hg)
  obtain ⟨hd',hb'⟩ := d.mixed_estimate hp hl.le (hb d hp hl)
  rcases hr.2.2.2 with ⟨hd,hl',_⟩|⟨hd,hl',_,hs'⟩
  · obtain ⟨hx,he⟩ := d.large_dichotomy h hm hd hl'.le hp hv' hb'
    exact he (hw d hp hd hl' hu hm hx)
  obtain ⟨b,g,hg,hs⟩ := d.best_plane_stable hd ht
  exact d.rectangle_excludes h hd hbad.2 hbad.1 hg.1 hs (d.miss_nonneg hp.1) hl.le hv' hd'
    (ha d hg hp hd hl' hu hm hs' hl)

end Gauss
end Strichartz.Free
