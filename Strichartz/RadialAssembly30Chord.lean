module

public import Strichartz.RadialAssembly30Admissible
import all Strichartz.RadialAssembly30Admissible

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Real
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
namespace Interval

def sqrtCheck (a b : Interval) : Bool :=
  decide (0≤b.lo ∧ b.lo^2≤a.lo ∧ 0≤b.hi ∧ a.hi≤b.hi^2)

theorem sqrtCheck_sound {a b : Interval} {x : ℝ} (hx : a.Contains x) (h : sqrtCheck a b=true) :
    b.Contains (√x) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := of_decide_eq_true h
  exact hx.sqrt h₀ h₁ h₂ h₃

end Interval

structure ChordBox where
  C : ℚ
  N : ℚ
  b : ℚ
  l : ℚ
  h : ℚ
  rootL : Interval
  rootH : Interval
  deriving Repr

namespace ChordBox
variable (r : ChordBox)
def slope : Interval := (Interval.point r.C).div (r.rootL.add r.rootH)
def intercept : Interval :=
  ((Interval.point r.C).mul r.rootL).add (r.slope.mul (Interval.point r.l)) |>.sub
    (((Interval.point r.N).mul (Interval.point r.b)).mul (Interval.point (1/2)))
def gradient : Interval := r.slope.add ((Interval.point r.N).div (Interval.point (2*r.b)))
def check : Bool := decide (0≤r.C ∧ 0≤r.N ∧ 0<r.b ∧ 0<(r.rootL.add r.rootH).lo) &&
  Interval.sqrtCheck (Interval.point (1-r.l)) r.rootL &&
  Interval.sqrtCheck (Interval.point (1-r.h)) r.rootH

theorem checks (hc : r.check=true) :
    0≤r.C ∧ 0≤r.N ∧ 0<r.b ∧ 0<(r.rootL.add r.rootH).lo ∧
    Interval.sqrtCheck (Interval.point (1-r.l)) r.rootL=true ∧
    Interval.sqrtCheck (Interval.point (1-r.h)) r.rootH=true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨hc.1.1.1,hc.1.1.2.1,hc.1.1.2.2.1,hc.1.1.2.2.2,hc.1.2,hc.2⟩

def profile (hc : r.check=true) : ArcBounds.Profile where
  C := r.C
  N := r.N
  b := r.b
  C_nonneg := by exact_mod_cast (r.checks hc).1
  N_nonneg := by exact_mod_cast (r.checks hc).2.1
  b_pos := by exact_mod_cast (r.checks hc).2.2.1

theorem roots {r : ChordBox} (hc : r.check=true) :
    r.rootL.Contains (√(1-(r.l:ℝ))) ∧ r.rootH.Contains (√(1-(r.h:ℝ))) := by
  have h := r.checks hc
  constructor
  · apply Interval.sqrtCheck_sound _ h.2.2.2.2.1
    simpa only [Rat.cast_sub,Rat.cast_one] using Interval.point_mem (1-r.l)
  · apply Interval.sqrtCheck_sound _ h.2.2.2.2.2
    simpa only [Rat.cast_sub,Rat.cast_one] using Interval.point_mem (1-r.h)

theorem slope_mem (hc : r.check=true) : r.slope.Contains ((r.profile hc).slope r.l r.h) := by
  exact (Interval.point_mem r.C).div ((roots hc).1.add (roots hc).2) (Or.inl (r.checks hc).2.2.2.1)

theorem intercept_mem (hc : r.check=true) : r.intercept.Contains ((r.profile hc).I r.l r.h) := by
  have h := ((Interval.point_mem r.C).mul (roots hc).1).add
    ((r.slope_mem hc).mul (Interval.point_mem r.l))
  have hh := h.sub (((Interval.point_mem r.N).mul (Interval.point_mem r.b)).mul (Interval.point_mem (1/2)))
  simpa only [intercept,ArcBounds.Profile.I,profile,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_inv,one_mul,div_eq_mul_inv] using hh

theorem gradient_mem (hc : r.check=true) : r.gradient.Contains ((r.profile hc).J r.l r.h) := by
  have hb : 0<2*r.b := mul_pos (by norm_num) (r.checks hc).2.2.1
  have hh := (r.slope_mem hc).add ((Interval.point_mem r.N).div (Interval.point_mem (2*r.b)) (Or.inl hb))
  simpa only [gradient,ArcBounds.Profile.J,profile,Rat.cast_mul,Rat.cast_ofNat] using hh

end ChordBox
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
