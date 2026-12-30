module

public import Strichartz.ArcBounds
import all Strichartz.ArcBounds
public import Mathlib.Data.Rat.Cast.Order
import all Mathlib.Data.Rat.Cast.Order

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Recentered polynomial certificates for the final time intervals.
The coefficient test is exact and proves strict positivity on the whole
closed interval, not at sampled time points. -/
noncomputable section
open Real
namespace Strichartz.ArcBounds.RadialPolynomial30

def eval : List ℝ → ℝ → ℝ
  | [],_ => 0
  | a::p,x => a+x*eval p x

def radius : List ℝ → ℝ
  | [] => 0
  | a::p => |a|+radius p

theorem radius_nonneg (p : List ℝ) : 0≤radius p := by
  induction p with
  | nil => rfl
  | cons a p ih => exact add_nonneg (abs_nonneg _) ih

theorem abs_eval_le (p : List ℝ) {x : ℝ} (hx : |x|≤1) : |eval p x|≤radius p := by
  induction p with
  | nil => simp only [eval,radius,abs_zero,le_refl]
  | cons a p ih =>
    calc
      |a+x*eval p x|≤|a|+|x*eval p x| := abs_add_le _ _
      _ = |a|+|x| * |eval p x| := by rw [abs_mul]
      _ ≤ |a|+1*radius p := add_le_add le_rfl
        (mul_le_mul hx ih (abs_nonneg _) (by norm_num))
      _ = radius (a::p) := by simp only [one_mul,radius]

theorem positive {a x : ℝ} {p : List ℝ} (hx : |x|≤1) (ha : radius p<a) :
    0<eval (a::p) x := by
  have hh : |x*eval p x|≤radius p := by
    rw [abs_mul]
    exact (mul_le_mul hx (abs_eval_le p hx) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hl := (abs_le.mp hh).1
  change 0<a+x*eval p x
  linarith

theorem recentered_abs_le {t c δ : ℝ} (hδ : 0<δ)
    (hl : c-δ≤t) (hu : t≤c+δ) : |(t-c)/δ|≤1 := by
  rw [abs_div,abs_of_pos hδ]
  apply (div_le_iff₀ hδ).mpr
  rw [one_mul,abs_le]
  constructor <;> linarith

theorem positive_on_interval {a t c δ : ℝ} {p : List ℝ} (hδ : 0<δ)
    (hl : c-δ≤t) (hu : t≤c+δ) (ha : radius p<a) :
    0<eval (a::p) ((t-c)/δ) := positive (recentered_abs_le hδ hl hu) ha

theorem positive_midpoint {a t l h : ℝ} {p : List ℝ} (hh : l<h)
    (hl : l≤t) (hu : t≤h) (ha : radius p<a) :
    0<eval (a::p) ((t-(l+h)/2)/((h-l)/2)) := by
  apply positive_on_interval (by linarith : 0<(h-l)/2) _ _ ha <;> linarith

def ratRadius : List ℚ → ℚ
  | [] => 0
  | a::p => |a|+ratRadius p

theorem ratRadius_cast (p : List ℚ) : (ratRadius p:ℝ)=radius (p.map (fun q : ℚ => (q:ℝ))) := by
  induction p with
  | nil => norm_num [ratRadius,radius]
  | cons a p ih => simp only [ratRadius,radius,List.map_cons,Rat.cast_add,Rat.cast_abs,ih]

theorem rational_positive {a : ℚ} {p : List ℚ} {x : ℝ}
    (hx : |x|≤1) (ha : ratRadius p<a) :
    0<eval ((a::p).map (fun q : ℚ => (q:ℝ))) x := by
  apply positive hx
  rw [←ratRadius_cast]
  change (ratRadius p:ℝ)<(a:ℝ)
  exact_mod_cast ha

end Strichartz.ArcBounds.RadialPolynomial30
