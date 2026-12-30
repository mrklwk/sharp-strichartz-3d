module

public import Strichartz.RadialPolynomial30
import all Strichartz.RadialPolynomial30
public import Strichartz.RadialEndpoint30Interval
import all Strichartz.RadialEndpoint30Interval

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A kernel-checkable positivity criterion for polynomials whose real
coefficients have rational interval enclosures. -/
noncomputable section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
open Strichartz.ArcBounds.RadialPolynomial30

def magnitude (a : Interval) : ℚ := max |a.lo| |a.hi|

theorem magnitude_nonneg (a : Interval) : 0≤magnitude a :=
  (abs_nonneg a.lo).trans (le_max_left _ _)

theorem Interval.Contains.abs_le {a : Interval} {x : ℝ} (hx : a.Contains x) :
    |x|≤(magnitude a:ℝ) := by
  have hl : -(magnitude a:ℝ)≤(a.lo:ℝ) := by
    have h : |a.lo|≤magnitude a := le_max_left _ _
    have hh : |(a.lo:ℝ)|≤(magnitude a:ℝ) := by exact_mod_cast h
    exact (_root_.abs_le.mp hh).1
  have hu : (a.hi:ℝ)≤(magnitude a:ℝ) := by
    have h : |a.hi|≤magnitude a := le_max_right _ _
    have hh : |(a.hi:ℝ)|≤(magnitude a:ℝ) := by exact_mod_cast h
    exact (_root_.abs_le.mp hh).2
  exact _root_.abs_le.mpr ⟨hl.trans hx.1,hx.2.trans hu⟩

def coefficientRadius : List Interval → ℚ
  | [] => 0
  | a::p => magnitude a+coefficientRadius p

theorem radius_le {p : List Interval} {q : List ℝ}
    (h : List.Forall₂ Interval.Contains p q) : radius q≤(coefficientRadius p:ℝ) := by
  induction h with
  | nil => simp only [radius,coefficientRadius,Rat.cast_zero,le_refl]
  | @cons a b p q hab hp ih =>
    simpa only [radius,coefficientRadius,Rat.cast_add] using add_le_add hab.abs_le ih

def positiveCheck : List Interval → Bool
  | [] => false
  | a::p => decide (coefficientRadius p<a.lo)

theorem positiveCheck_sound {p : List Interval} {q : List ℝ} {x : ℝ}
    (h : List.Forall₂ Interval.Contains p q) (hc : positiveCheck p=true) (hx : |x|≤1) :
    0<eval q x := by
  cases h with
  | nil => simp [positiveCheck] at hc
  | @cons a b p q hab hp =>
    have hh : coefficientRadius p<a.lo := of_decide_eq_true hc
    have hh' : (coefficientRadius p:ℝ)<(a.lo:ℝ) := by exact_mod_cast hh
    exact positive hx ((radius_le hp).trans_lt (hh'.trans_le hab.1))

theorem positiveCheck_interval {p : List Interval} {q : List ℝ} {t l h : ℝ}
    (hp : List.Forall₂ Interval.Contains p q) (hc : positiveCheck p=true)
    (hh : l<h) (ht : l≤t) (ht' : t≤h) :
    0<eval q ((t-(l+h)/2)/((h-l)/2)) := by
  exact positiveCheck_sound hp hc (recentered_abs_le (by linarith : 0<(h-l)/2)
    (by linarith) (by linarith))

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
