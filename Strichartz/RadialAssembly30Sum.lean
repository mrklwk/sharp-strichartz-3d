module

public import Strichartz.RadialAssembly30Chord
import all Strichartz.RadialAssembly30Chord

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! An exact rational enclosure of the piecewise common Gaussian overlap
bound. The branch is checked on the full certified radius interval. -/
noncomputable section
open Real
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30

structure SumBox where
  time : ℚ
  radius : Interval
  smallRoot : Interval
  largeRoot : Interval
  large : Bool
  deriving Repr

namespace SumBox
variable (r : SumBox)
def radiusSquare : Interval := Interval.point (191/1000*(1+r.time^2))
def largeSquare : Interval := (r.radius.add (Interval.point r.time)).div (Interval.point (1+r.time))
def bound : Interval := if r.large then (Interval.point 2).mul r.largeRoot
  else ((Interval.point 1).add r.radius).div r.smallRoot

def check : Bool := Interval.sqrtCheck r.radiusSquare r.radius &&
  if r.large then decide (2*(1-r.time)<1+r.radius.lo ∧ 0<1+r.time) &&
    Interval.sqrtCheck r.largeSquare r.largeRoot
  else decide (1+r.radius.hi≤2*(1-r.time) ∧ 0<r.smallRoot.lo) &&
    Interval.sqrtCheck (Interval.point (1-r.time^2)) r.smallRoot

theorem radius_mem (hc : r.check=true) : r.radius.Contains (ArcBounds.radius r.time) := by
  have hc' := hc
  unfold check at hc'
  rw [Bool.and_eq_true] at hc'
  have hh := hc'.1
  apply Interval.sqrtCheck_sound _ hh
  unfold radiusSquare
  convert Interval.point_mem (191/1000*(1+r.time^2)) using 1 <;> push_cast <;> ring

theorem bound_mem (hc : r.check=true) : r.bound.Contains (ArcBounds.sumLimit r.time) := by
  have hr := r.radius_mem hc
  have hc' := hc
  unfold check at hc'
  rw [Bool.and_eq_true] at hc'
  have hcheck := hc'.2
  cases hb : r.large
  · simp only [hb,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at hcheck
    have hbranch : 1+ArcBounds.radius r.time≤2*(1-(r.time:ℝ)) := by
      have hrat : (1:ℝ)+r.radius.hi≤2*(1-(r.time:ℝ)) := by exact_mod_cast hcheck.1.1
      linarith only [hr.2,hrat]
    have hs : r.smallRoot.Contains (√(1-(r.time:ℝ)^2)) := by
      apply Interval.sqrtCheck_sound _ hcheck.2
      convert Interval.point_mem (1-r.time^2) using 1 <;> push_cast <;> ring
    simp only [bound,hb,Bool.false_eq_true,if_false,ArcBounds.sumLimit,if_pos hbranch]
    simpa only [Rat.cast_one] using ((Interval.point_mem 1).add hr).div hs (Or.inl hcheck.1.2)
  · simp only [hb,if_true,Bool.and_eq_true,decide_eq_true_eq] at hcheck
    have hbranch : ¬1+ArcBounds.radius r.time≤2*(1-(r.time:ℝ)) := by
      have hrat : 2*(1-(r.time:ℝ))<(1:ℝ)+r.radius.lo := by exact_mod_cast hcheck.1.1
      linarith only [hr.1,hrat]
    have hs : r.largeSquare.Contains ((ArcBounds.radius r.time+(r.time:ℝ))/(1+(r.time:ℝ))) := by
      have hh := (hr.add (Interval.point_mem r.time)).div (Interval.point_mem (1+r.time)) (Or.inl hcheck.1.2)
      simpa only [largeSquare,Rat.cast_add,Rat.cast_one] using hh
    have hl := Interval.sqrtCheck_sound hs hcheck.2
    simp only [bound,hb,if_pos rfl,ArcBounds.sumLimit,if_neg hbranch]
    exact (Interval.point_mem 2).mul hl

end SumBox
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
