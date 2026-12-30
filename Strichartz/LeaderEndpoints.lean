module

public import Strichartz.LeaderArcFlow
import all Strichartz.LeaderArcFlow
public import Strichartz.SharpExtractCases
import all Strichartz.SharpExtractCases

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Endpoint comparisons for an actual late maximizer
The plane-only overlap bound is weak at its endpoint. We enlarge the
deficit by an arbitrarily small amount to retain that endpoint. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Classical Topology
namespace Strichartz.ArcBounds
open Affine

theorem Profile.anti (p : Profile) {a b : ℝ} (h : a ≤ b) : p.value b ≤ p.value a :=
  sub_le_sub (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left h 1)) p.C_nonneg)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) p.N_nonneg)

theorem small_closed {t x D m J B X Y : ℝ}
    (ht : 0 < t) (hm : m ≤ 1) (hp : m ≤ 639/1000*(1+t^2))
    (hs : 29/66*(1-m) ≤ D) (hD : D < 29/200)
    (hx : x ≤ min (1/2) (min (planar t D) (pair t D)))
    (h : ∀ m' D' : ℝ, m' ≤ m → m' ≤ 1 → m' < 639/1000*(1+t^2) →
      29/66*(1-m') ≤ D' → D' < 29/200 →
      x ≤ min (1/2) (min (planar t D') (pair t D')) → obj J B X D' x < Y) :
    obj J B X D x ≤ Y := by
  have hc : Continuous (fun d => obj J B X d x) := by unfold obj; fun_prop
  refine le_of_tendsto (hc.continuousWithinAt (x:=D) (s:=Set.Ioi D) |>.tendsto) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hD)]
    with d hd hd'
  change D < d at hd
  change d < 29/200 at hd'
  obtain ⟨hh,hp',hq'⟩ := (show x ≤ 1/2 ∧ x ≤ planar t D ∧ x ≤ pair t D by
    simpa only [le_min_iff] using hx)
  refine (h (m-(d-D)) d (by linarith) (by linarith) (by linarith) (by linarith) hd'
    (le_min hh (le_min (hp'.trans ?_) (hq'.trans ?_)))).le
  · exact div_le_div_of_nonneg_right (add_le_add_left hd.le _) (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd.le (by norm_num)) (by positivity)

end Strichartz.ArcBounds
namespace Strichartz.Free.Decomposition
open Lens Variational SmoothMax Extract Center Gauss ArcBounds Affine
variable {F : H} {ι : Type} (d : Decomposition F ι) [Countable ι] [Nonempty ι] {n : ℕ}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem large_endpoint (h : LateMaximum n F) (hD : 29/200 ≤ 1-d.headPlane)
    {J B X : ℝ} (hB : 0 ≤ B) (hX : 0 ≤ X)
    (left : obj J B X (29/200) (min (1/2) (planar d.t (29/200))) < 0)
    (cross : 29/200 ≤ crossLarge d.t → obj J B X (crossLarge d.t) (1/2) < 0) :
    obj J B X (1-d.headPlane) d.mixedPlane < 0 :=
  large_deficit (div_pos d.tail_pos d.first_pos) hB hX hD (d.mixed_complete h) left cross

theorem small_endpoint (h : LateMaximum n F) (hD : 1-d.headPlane < 29/200)
    (hs : d.StablePlane) (hp : ¬ PlaneLarge F)
    {J B X : ℝ} (hX : 0 ≤ X) (hc : Checks d.t J B X) :
    obj J B X (1-d.headPlane) d.mixedPlane ≤ 0 := by
  obtain ⟨a,p,hw,he⟩ := hs
  have hm : d.planeHit p^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by
    unfold planeHit
    simpa only [d.plane.norm_eq_one,hw.1,one_mul] using norm_inner_le_norm (𝕜:=ℂ) (d.g o₁) p)
  have ht : 0 < d.t := div_pos d.tail_pos d.first_pos
  exact small_closed ht hm (d.plane_constraint hp hw) he hD (d.mixed_complete h)
    (fun _ _ _ hm' hp' hs' hD' hx => hc.negative ht.le hm' hp' hs' hD' hX hx)

theorem radial_endpoint (h : LateMaximum n F) (hD : 1-d.headPlane < 29/200)
    (hp : ¬ PlaneLarge F) (hn : ¬ Large F)
    {a b : ℂ} {g r : PlaneH} {v : LineH} (hg : Width a g)
    (hs : 29/66*(1-d.planeHit g^2) ≤ 1-d.headPlane)
    (hr : Width b r) (hv : Width b v)
    {u t₁ J B X k E₁ E₂ A L R q₀ q₁ : ℝ} {p q : ArcBounds.Profile} {I : Set ℝ}
    (ht₁ : d.t ≤ t₁) (ht₁' : t₁ < 1) (hk : 0 ≤ k)
    (h₁ : Radial p u E₁ (d.lineSaving I q₀ q₁) (d.lineHit v) k)
    (h₂ : Radial q (1-d.planeHit g^2) E₂ (d.planeSaving I q₀ q₁) (d.planeHit r) k)
    (hu : 0 ≤ u) (hu' : u ≤ lineMax) (hV : 2*u/3 ≤ d.gap₆) (hδ : 46/100*u ≤ d.gap₁₀)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hR : 0 ≤ R) (hX : 0 ≤ X)
    (hz : Checks d.t (intercept p q t₁ J A (k*sumLimit t₁-E₁-E₂)) (planarCoeff q t₁ B A) X)
    (he : Checks d.t (intercept p q t₁ J A (k*sumLimit t₁-E₁-E₂) - lineCoeff p L R A*(104/1000))
      (planarCoeff q t₁ B A) X) :
    obj J B X (1-d.headPlane) d.mixedPlane ≤
      L*d.gap₆ + R*d.gap₁₀ + A*(d.lineSaving I q₀ q₁ + d.planeSaving I q₀ q₁) := by
  have hm : d.planeHit g^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by
    unfold planeHit
    simpa only [d.plane.norm_eq_one,hg.1,one_mul] using norm_inner_le_norm (𝕜:=ℂ) (d.g o₁) g)
  have ht : 0 < d.t := div_pos d.tail_pos d.first_pos
  apply small_closed ht hm (d.plane_constraint hp hg) hs hD (d.mixed_complete h)
  intro m' D' hm' hm₁ hp' hs' hD' hx
  have hw := d.overlap_sum_constraint hn hr hv ht₁ ht₁'
  have hb : p.value u + q.value (1-m') - (k*sumLimit t₁-E₁-E₂) ≤
      d.lineSaving I q₀ q₁ + d.planeSaving I q₀ q₁ := by
    linarith only [q.anti (sub_le_sub_left hm' 1),h₁.bound,h₂.bound,mul_le_mul_of_nonneg_left hw hk]
  have hy := final_case ht.le ht₁ hm₁ hp' hs' hD' hu hu' hV hδ hA hL hR hX hx hb hz he
  linarith only [hy]

end Strichartz.Free.Decomposition
