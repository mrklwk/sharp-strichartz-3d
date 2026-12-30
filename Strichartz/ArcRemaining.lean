module

public import Strichartz.CenterArcs
import all Strichartz.CenterArcs
public import Strichartz.SharpBlocks
import all Strichartz.SharpBlocks

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The centering estimates are now supplied by proofs. The remaining
time hypothesis contains only the radial construction and its endpoint checks. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free
namespace Decomposition
open Variational SmoothMax Lens Gauss TwoArcs ArcBounds Affine
variable {F : H} {ι : Type} (d : Decomposition F ι)

def RadialRectangle (g : PlaneH) (u : ℝ) :=
  ∃ (c : TwoArcs.Data) (I : Set ℝ) (p q : ArcBounds.Profile)
      (b : ℂ) (r : PlaneH) (v : LineH) (t₁ y k E₁ E₂ : ℝ),
    c.Admissible d.t ∧ MeasurableSet I ∧ (CoefficientsMatch c Center.Coefficients.secondRow ∨
      CoefficientsMatch c Center.Coefficients.thirdRow) ∧ 0 < c.q₀ ∧ c.q₀ ≤ c.q₁ ∧
    Width b r ∧ Width b v ∧ d.t ≤ t₁ ∧ t₁ < 1 ∧ 0 < y ∧ y^3 = Schmidt.w d.t ∧ 0 ≤ k ∧
    Radial p u E₁ (d.arcLine c I) (d.lineHit v) k ∧
    Radial q (1-d.planeHit g^2) E₂ (d.arcPlane c I) (d.planeHit r) k ∧
    Checks d.t (intercept p q t₁ (c.base d.t y) (c.amp d.t) (k*sumLimit t₁-E₁-E₂))
      (planarCoeff q t₁ (c.plane d.t) (c.amp d.t)) (c.mixed d.t) ∧
    Checks d.t (intercept p q t₁ (c.base d.t y) (c.amp d.t) (k*sumLimit t₁-E₁-E₂) -
      lineCoeff p (c.sixth d.t) (c.tenth d.t) (c.amp d.t)*(104/1000))
      (planarCoeff q t₁ (c.plane d.t) (c.amp d.t)) (c.mixed d.t)

variable [Countable ι] [Nonempty ι]

theorem RadialRectangle.rectangle {g : PlaneH} {u : ℝ} (h : d.RadialRectangle g u) :
    d.Rectangle g u := by
  obtain ⟨c,I,p,q,b,r,v,t₁,y,k,E₁,E₂,ha,hI,hrow,hq₀,hq,hr,hv,ht,ht',hy,hey,hk,h₁,h₂,hz,he⟩ := h
  have hc : d.Centered c I := hrow.elim
    (fun h => d.centered_second h hq₀ hq hI) (fun h => d.centered_third h hq₀ hq hI)
  exact ⟨c,I,p,q,b,r,v,t₁,y,k,E₁,E₂,ha,hI,hc,hr,hv,ht,ht',hy,hey,hk,h₁,h₂,hz,he⟩

end Decomposition
namespace Gauss

def RadialTimeBounds :=
  ∀ {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι)
    {a b : ℂ} {g : PlaneH} {p : LineH}, d.BestPlane b g → d.BestLine a p →
      1-d.headPlane < 29/200 → 59/200 < d.t → d.t < 281/500 →
      d.MixedLimit → d.Separated → d.miss p < 39/250 → d.RadialRectangle g (d.miss p)

theorem time_bounds_of_radial (ha : RadialTimeBounds) : TimeBounds := by
  intro F ι hi hn d a b g p hg hp hd ht hu hm hs hv
  exact (ha d hg hp hd ht hu hm hs hv).rectangle d

end Gauss
end Strichartz.Free
