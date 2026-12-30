module

public import Mathlib.Data.Real.Basic
import all Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
import all Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Positivity certificates for the leading Schmidt term

Put t = (14+9r)/25. One affine separator replaces the subdivision of the
degree-30 endpoint polynomials. Lean checks the resulting linear combinations
of powers, r^i(1−r), and squares over the reals.
-/
noncomputable section
namespace Strichartz.Schmidt

def w (t : ℝ) := 1 + t^2
def j (t : ℝ) := 54/100 + t/2
def R (t : ℝ) := 1 - 3/20 * w t
def A (t : ℝ) := 2*t*R t*(1-j t)
def U (t : ℝ) := (j t)^2*(R t)^2
def Q (t : ℝ) := (1-(j t)^2)*(R t)^2 - 17/10*A t + 81/2000*(w t)^2
def d (t x : ℝ) := 1 - 42/31*t^2*x - 11/31*t^4*(2*x/3-1/9)
def L (t x : ℝ) :=
  Q t + 112867/300000 * (
    A t * (2*(16985/10000*d t x + 258/10000*x) + 7047/10000 + 9987/10000*(805/1000))
    + 2*(U t*d t x+t^2*x) + U t + t^2/3)

def T (s : ℝ) := s^4 - 3/10*s^7 + 63/1000*s^10
def slope : ℝ := (4 - 14*(3/20) + 10*(63/1000))/3

theorem constants : T 1 = 763/1000 ∧ slope = 253/300 ∧ 0 < slope := by
  norm_num [T, slope]

/-- The polynomial remaining after removing the double root at one. -/
def H (s : ℝ) := (241 + 482*s + 723*s^2 - 1566*s^3 - 855*s^4 -
  144*s^5 + 567*s^6 + 378*s^7 + 189*s^8)/3000

theorem factor (s : ℝ) :
    T s - T 1 - slope*(s^3-1) = (s-1)^2*H s := by
  unfold T slope H
  ring

/-- The quotient and remainder on division by (s−59/61)^2
both have positive coefficients. This handles the whole half-line. -/
theorem H_pos {s : ℝ} (hs : 0 ≤ s) : 1/10000 < H s := by
  have h (k : ℕ) := mul_nonneg (sq_nonneg (s-59/61)) (pow_nonneg hs k)
  unfold H
  linarith only [hs, h 0, h 1, h 2, h 3, h 4, h 5, h 6]

theorem reciprocal_pos {s : ℝ} (hs : 0 ≤ s) :
    0 < (189 + 378*s + 567*s^2 - 144*s^3 - 855*s^4 -
    1566*s^5 + 723*s^6 + 482*s^7 + 241*s^8)/3000 := by
  rcases hs.eq_or_lt with he | hp
  · rw [← he]; norm_num
  have h (k : ℕ) := mul_nonneg (sq_nonneg (1-59/61*s)) (pow_nonneg hs k)
  linarith only [h 0, h 1, h 2, h 3, h 4, h 5, h 6, pow_pos hp 7, pow_pos hp 8]

theorem tangent {s : ℝ} (hs : 0 ≤ s) :
    T 1 + slope*(s^3-1) ≤ T s := by
  have hh := mul_nonneg (sq_nonneg (s-1)) ((show (0:ℝ) ≤ 1/10000 by norm_num).trans (H_pos hs).le)
  linarith only [factor s, hh]

def coord (r : ℝ) := (14+9*r)/25
def line (r : ℝ) := 8355/10000 + 8/100*r

variable {r : ℝ}

private theorem step (h : 0 ≤ r) (g : r ≤ 1) (n : ℕ) :
    0 ≤ r^n*(1-r) := mul_nonneg (pow_nonneg h n) (sub_nonneg.mpr g)

theorem Q_pos_coord (h : 0 ≤ r) (g : r ≤ 1) : 1/10000 < Q (coord r) := by
  unfold Q A R w j coord
  linarith only [sq_nonneg (r-4/25), h, sq_nonneg r,
    step h g 2, step h g 3, step h g 4, step h g 5]

theorem left_endpoint (h : 0 ≤ r) (g : r ≤ 1) : L (coord r) 0 < line r := by
  unfold L Q U A R j w d coord line
  linarith only [h, pow_nonneg h 2, pow_nonneg h 3, pow_nonneg h 4, pow_nonneg h 5,
    pow_nonneg h 6, pow_nonneg h 7, pow_nonneg h 8, pow_nonneg h 9, pow_nonneg h 10,
    step h g 1, step h g 2, step h g 3, step h g 4, step h g 5,
    step h g 6, step h g 7, step h g 8, step h g 9]

theorem right_endpoint (h : 0 ≤ r) (g : r ≤ 1) : L (coord r) (1/2) < line r := by
  unfold L Q U A R j w d coord line
  linarith only [h, pow_nonneg h 2, pow_nonneg h 3, pow_nonneg h 4, pow_nonneg h 5,
    pow_nonneg h 6, pow_nonneg h 7, pow_nonneg h 8, pow_nonneg h 9, pow_nonneg h 10,
    step h g 1, step h g 2, step h g 3, step h g 4, step h g 5,
    step h g 6, step h g 7, step h g 8, step h g 9]

theorem line_lt_cube (h : 0 ≤ r) (g : r ≤ 1) :
    (line r)^3 < w (coord r)*(T 1)^3 := by
  unfold line w coord T
  linarith only [h, sq_nonneg r, step h g 2]

theorem affine (t x : ℝ) : L t x = (1-2*x)*L t 0 + (2*x)*L t (1/2) := by
  unfold L d
  ring

/-- Simultaneous strict comparison for every t and every x in the box.
The real y stands for the cube root of 1+t². -/
theorem comparison {t x y : ℝ} (ht : 14/25 ≤ t) (ht' : t ≤ 23/25)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : y^3 = w t) :
    0 < Q t ∧ L t x < y * T 1 := by
  let u := (25*t-14)/9
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : u ≤ 1 := by dsimp [u]; linarith
  have he : coord u = t := by dsimp [coord, u]; ring
  have hq := Q_pos_coord hu hv
  have h0 := left_endpoint hu hv
  have h1 := right_endpoint hu hv
  have hc := line_lt_cube hu hv
  rw [he] at hq h0 h1 hc
  have hl : L t x < line u := by
    rw [affine]
    have ha : 0 ≤ 1-2*x := by linarith
    have hb : 0 ≤ 2*x := by linarith
    have hmax : max (L t 0) (L t (1/2)) < line u := max_lt h0 h1
    have hle := mul_le_mul_of_nonneg_left (le_max_left (L t 0) (L t (1/2))) ha
    have hre := mul_le_mul_of_nonneg_left (le_max_right (L t 0) (L t (1/2))) hb
    linarith only [hle, hre, hmax]
  rw [← hy, ← mul_pow] at hc
  have hh : line u < y*T 1 := by
    by_contra! hbad
    have hpos : 0 ≤ y := by
      by_contra! hn
      have hz := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hn.le
      unfold w at hy
      linarith only [hz, hy, sq_nonneg t]
    have ht1 : 0 ≤ T 1 := by rw [constants.1]; norm_num
    exact (not_le_of_gt hc) (pow_le_pow_left₀ (mul_nonneg hpos ht1) hbad 3)
  exact ⟨by linarith only [hq], hl.trans hh⟩

end Strichartz.Schmidt
