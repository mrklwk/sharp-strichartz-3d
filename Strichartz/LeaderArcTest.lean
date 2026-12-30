module

public import Strichartz.LeaderCompare
import all Strichartz.LeaderCompare

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Gaussian extraction from the two radial inequalities and endpoint tests
All powers and cutoffs refer to the original free solution. The two
radial expansions and their arithmetic checks remain hypotheses.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Decomposition
open Lens Variational SmoothMax Extract Gauss ArcBounds
variable {F : H} {ι : Type} (d : Decomposition F ι) [Countable ι] [Nonempty ι] {n : ℕ}

set_option maxHeartbeats 800000 in
theorem extract_two_arcs (h : LateMaximum n F) (hD : 1-d.headPlane < 29/200)
    {a b : ℂ} {g r : PlaneH} {v : LineH} (hg : Width a g)
    (hs : 29/66*(1-d.planeHit g^2) ≤ 1-d.headPlane)
    (hr : Width b r) (hv : Width b v)
    {u t₁ k E₁ E₂ q₀ q₁ y : ℝ} {p q : ArcBounds.Profile} {I : Set ℝ}
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁) (hI : MeasurableSet I)
    (hy : 0 < y) (hey : y^3 = Schmidt.w d.t)
    (ht₁ : d.t ≤ t₁) (ht₁' : t₁ < 1) (hk : 0 ≤ k)
    (h₁ : Radial p u E₁ (d.lineSaving I q₀ q₁) (d.lineHit v) k)
    (h₂ : Radial q (1-d.planeHit g^2) E₂ (d.planeSaving I q₀ q₁) (d.planeHit r) k)
    (hu : 0 ≤ u) (hu' : u ≤ lineMax) (hV : 2*u/3 ≤ d.gap₆) (hδ : 46/100*u ≤ d.gap₁₀)
    (hz : Checks d.t (intercept p q t₁ (ArcTest.intercept d.t y q₀ q₁)
      (ArcTest.coeff d.t) (k*sumLimit t₁-E₁-E₂))
      (planarCoeff q t₁ (ArcTest.B d.t q₁) (ArcTest.coeff d.t)) (ArcTest.X d.t q₁))
    (he : Checks d.t (intercept p q t₁ (ArcTest.intercept d.t y q₀ q₁)
      (ArcTest.coeff d.t) (k*sumLimit t₁-E₁-E₂) -
      lineCoeff p (ArcTest.M d.t q₀) (ArcTest.N d.t q₀) (ArcTest.coeff d.t)*(104/1000))
      (planarCoeff q t₁ (ArcTest.B d.t q₁) (ArcTest.coeff d.t)) (ArcTest.X d.t q₁)) :
    Large F ∨ PlaneLarge F := by
  by_contra! hn
  have hA := (ArcTest.signs (t:=d.t) (div_nonneg (sqrt_nonneg _) d.first_pos.le) (d.leader h).2).1
  have hc : 0 < Center.scale := by have := law.value_pos; unfold Center.scale; positivity
  have hq₁ := hq₀.trans_le hq
  have hq₀' : 0 ≤ Center.lineRate q₀ := sq_nonneg _
  apply (d.arc_comparison h hq₀ hq hI hy hey).not_ge
  exact d.radial_endpoint h hD hn.2 hn.1 hg hs hr hv ht₁ ht₁' hk h₁ h₂ hu hu' hV hδ
    (by unfold ArcTest.coeff; positivity) (by unfold ArcTest.M; positivity)
    (by unfold ArcTest.N; positivity) (by unfold ArcTest.X; positivity) hz he

end Strichartz.Free.Decomposition
