module

public import Strichartz.ArcCombine
import all Strichartz.ArcCombine

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The two numerical endpoint tests suffice, including the endpoint
in the upper bound on the first planar overlap. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
open Variational SmoothMax Lens Gauss TwoArcs ArcBounds Affine
variable {F : H} {ι : Type} (d : Decomposition F ι) {n : ℕ}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

def BestPlane (a : ℂ) (g : PlaneH) :=
  Width a g ∧ Stability.below (d.g o₁) (d.planeHit g^2)

theorem best_plane_stable (hd : 1-d.headPlane < 29/200) (ht : ¬Stability.Exception) :
    ∃ a g, d.BestPlane a g ∧ 29/66*(1-d.planeHit g^2) ≤ 1-d.headPlane := by
  rw [← Stability.deficit_head] at hd ⊢
  have hu := d.plane.norm_eq_one o₁
  obtain ⟨a,G,hG,hm,hq,hl⟩ := Stability.six_overlap hu hd
  refine ⟨a,G,⟨hG,hm⟩,?_⟩
  by_contra! h
  exact ht ⟨_,a,G,hu,hG,hm,hd,hq,hl,h⟩

def Rectangle (g : PlaneH) (u : ℝ) :=
  ∃ (c : TwoArcs.Data) (I : Set ℝ) (p q : ArcBounds.Profile)
      (b : ℂ) (r : PlaneH) (v : LineH) (t₁ y k E₁ E₂ : ℝ),
    c.Admissible d.t ∧ MeasurableSet I ∧ d.Centered c I ∧
    Width b r ∧ Width b v ∧ d.t ≤ t₁ ∧ t₁ < 1 ∧ 0 < y ∧ y^3 = Schmidt.w d.t ∧ 0 ≤ k ∧
    Radial p u E₁ (d.arcLine c I) (d.lineHit v) k ∧
    Radial q (1-d.planeHit g^2) E₂ (d.arcPlane c I) (d.planeHit r) k ∧
    Checks d.t (intercept p q t₁ (c.base d.t y) (c.amp d.t) (k*sumLimit t₁-E₁-E₂))
      (planarCoeff q t₁ (c.plane d.t) (c.amp d.t)) (c.mixed d.t) ∧
    Checks d.t (intercept p q t₁ (c.base d.t y) (c.amp d.t) (k*sumLimit t₁-E₁-E₂) -
      lineCoeff p (c.sixth d.t) (c.tenth d.t) (c.amp d.t)*(104/1000))
      (planarCoeff q t₁ (c.plane d.t) (c.amp d.t)) (c.mixed d.t)

variable [Countable ι] [Nonempty ι]
set_option maxHeartbeats 1400000 in
theorem rectangle_excludes (h : LateMaximum n F) (hD : 1-d.headPlane < 29/200)
    (hp : ¬PlaneLarge F) (hn : ¬Large F) {a : ℂ} {g : PlaneH} (hg : Width a g)
    (hs : 29/66*(1-d.planeHit g^2) ≤ 1-d.headPlane)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 39/250)
    (hV : 2*u/3 ≤ d.gap₆) (hδ : 23/50*u ≤ d.gapG) : ¬d.Rectangle g u := by
  rintro ⟨c,I,p,q,b,r,v,t₁,y,k,E₁,E₂,ha,_,hi,hr,hv,ht₁,ht₁',hy,hey,hk,h₁,h₂,hz,he⟩
  have hm : d.planeHit g^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by
    unfold planeHit
    simpa only [d.plane.norm_eq_one,hg.1,one_mul] using norm_inner_le_norm (𝕜:=ℂ) (d.g o₁) g)
  have ht : 0 < d.t := div_pos d.tail_pos d.first_pos
  apply (d.combined h ha hi hy hey).not_ge
  apply small_closed ht hm (d.plane_constraint hp hg) hs hD (d.mixed_complete h)
  intro m' D' hm' hm₁ hp' hs' hD' hx
  have hw := d.overlap_sum_constraint hn hr hv ht₁ ht₁'
  have hb : p.value u + q.value (1-m') - (k*sumLimit t₁-E₁-E₂) ≤
      d.arcLine c I + d.arcPlane c I := by
    linarith only [q.anti (sub_le_sub_left hm' 1),h₁.bound,h₂.bound,mul_le_mul_of_nonneg_left hw hk]
  have hδ' : 46/100*u ≤ d.gapG := by linarith only [hδ]
  have hu₂ : u ≤ lineMax := by unfold lineMax; linarith only [hu']
  have hh := final_case ht.le ht₁ hm₁ hp' hs' hD' hu hu₂ hV hδ'
    ha.amp ha.sixth ha.tenth ha.mixed hx hb hz he
  linarith only [hh]

end Strichartz.Free.Decomposition
