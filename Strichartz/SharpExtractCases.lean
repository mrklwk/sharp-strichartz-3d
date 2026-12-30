module

public import Strichartz.SharpExtractFailed
import all Strichartz.SharpExtractFailed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Explicit remaining alternatives in the 3D Gaussian extraction argument

For an actual late compact maximizer, either one finds a Gaussian of
squared overlap above 0.191, or one gets a specific projection obstruction,
a large deficit, a failure of planar stability, or separated widths.
-/
noncomputable section
open Real
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
open Gauss
variable {F : H} {ι : Type} (d : Decomposition F ι) {n : ℕ}

def StablePlane : Prop :=
  ∃ (a : ℂ) (p : PlaneH), Width a p ∧ 29/66*(1-d.planeHit p^2) ≤ 1-d.headPlane

def Separated : Prop :=
  ∃ (a : ℂ) (p : PlaneH), Width a p ∧
    ArcBounds.lo d.t < 1-d.headPlane ∧
    1-639/1000*(1+d.t^2) ≤ 1-d.planeHit p^2 ∧
    1-d.planeHit p^2 ≤ (1-d.headPlane)/(439/1000) ∧
    ∀ q : LineH, Width a q →
      d.planeHit p + d.lineHit q ≤ ArcBounds.sumLimit d.t ∧
      ∀ u : LineH, ‖u‖ = 1 → 844/1000 ≤ d.lineHit u^2 → ‖⟪u,q⟫_ℂ‖^2 < 98/100

variable [Countable ι]

theorem extraction_cases (hm : LateMaximum n F) :
    Large F ∨ ProjectionObstruction F ∨
      (29/200 ≤ 1-d.headPlane ∧ 9/50 < d.t ∧ d.t < 3/5) ∨
      (1-d.headPlane < 29/200 ∧ (¬d.StablePlane ∨
        (109/500 < d.t ∧ d.t < 3/5 ∧ d.Separated))) := by
  by_cases h : Large F
  · exact Or.inl h
  by_cases h' : PlaneLarge F
  · exact Or.inr (Or.inl (h'.obstruction hm h))
  have h₃ := (d.direct_weight hm).2
  refine Or.inr (Or.inr ?_)
  rcases le_or_gt (29/200) (1-d.headPlane) with hd | hd
  · exact Or.inl ⟨hd,lt_of_not_ge fun he => hd.not_gt (d.small_tail_plane hm he),h₃⟩
  refine Or.inr ⟨hd,or_iff_not_imp_left.mpr ?_⟩
  intro hstable
  obtain ⟨a,p,hp,hs⟩ := not_not.mp hstable
  obtain ⟨ht,h₁,h₂⟩ := d.near_plane_radius h' hp hd hs
  refine ⟨ht,h₃,a,p,hp,?_,h₁,h₂,fun q hq => ⟨?_,?_⟩⟩
  · unfold ArcBounds.lo
    have ht₀ : 0 ≤ d.t := by linarith only [ht]
    linarith only [h₁,hs,pow_le_pow_left₀ ht₀ h₃.le 2]
  · exact d.overlap_sum_constraint h hp hq le_rfl (by linarith only [h₃])
  · intro u hu hy
    exact lt_of_not_ge fun hge => h (d.extract_near hm hp hq hu
      (by linarith only [hd,hs]) hy hge)

omit [Countable ι] in
theorem extract_small_tail (hm : LateMaximum n F) (ht : d.t ≤ 9/50)
    (hp : d.StablePlane) (hq : ¬ ProjectionObstruction F) :
    Large F := by
  obtain ⟨a,p,hw,hs⟩ := hp
  by_contra h
  exact hq ((d.small_tail_extract hm ht hw hs).obstruction hm h)

end Strichartz.Free.Decomposition
