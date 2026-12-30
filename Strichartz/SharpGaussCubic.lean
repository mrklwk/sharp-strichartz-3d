module

public import Strichartz.SharpGaussClose
import all Strichartz.SharpGaussClose

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Bounding the signed cubic by the quadratic moment and the free norm

A weighted Young inequality at the scale of the L² residual controls the
absolute value of the cubic. The existing unconditional bound for the
free norm suffices here.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

theorem coarse_value : value J ≤ (115/100)*constant := by
  have hc := constant_pos
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 32*√3)
  refine value_cubic.trans ?_
  rw [mul_pow (115/100:ℝ)]
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),mul_pow, ← pow_mul constant]
  unfold constant
  rw [show (3:ℕ)*2 = 6 from rfl, mul_pow (1/2:ℝ), ← Real.rpow_mul_natCast
    (by norm_num : (0:ℝ) ≤ 3/5),show (3/2:ℝ)*↑(6:ℕ) = ↑(9:ℕ) by norm_num,Real.rpow_natCast]
  norm_num

private theorem root_cube {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx,show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,Real.rpow_one]

private theorem root_ten {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^10 = x^(10/3:ℝ) := by
  rw [← Real.rpow_mul_natCast hx,show (1/3:ℝ)*↑(10:ℕ) = 10/3 by norm_num]

private theorem young_cubic (z : ℂ) {q : ℝ} (hq : 0 ≤ q) :
    4*q*‖z‖^3 ≤ q^4*‖z‖^2 + 3*density z := by
  let y := ‖z‖^(1/3:ℝ)
  have hy : 0 ≤ y := by unfold y; positivity
  have he : 4*q*(y^3)^3 ≤ q^4*(y^3)^2 + 3*y^10 := by
    have hp : 0 ≤ y^6 * (q-y)^2 * (q^2+2*q*y+3*y^2) := by positivity
    linarith only [hp]
  simpa only [y,root_cube (norm_nonneg _),root_ten (norm_nonneg _),density] using he

private theorem weighted_cubic (z b : ℂ) {q : ℝ} (hq : 0 ≤ q) :
    4*q*|density b * (‖z‖^2*z.re)| ≤ q^4 * (density b*‖z‖^2) + 3*density (z*b) := by
  have hb : 0 ≤ density b := by unfold density; positivity
  have he : density (z*b) = density z * density b := by
    unfold density
    rw [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [abs_mul,abs_of_nonneg hb,abs_mul,abs_of_nonneg (sq_nonneg _),he]
  have hr : ‖z‖^2 * |z.re| ≤ ‖z‖^3 := by
    simpa only [pow_succ ‖z‖ 2] using
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (sq_nonneg ‖z‖)
  have h := (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4*q)).trans (young_cubic z hq)
  linarith only [mul_le_mul_of_nonneg_left h hb]

variable {f g : H} {c s : ℝ}

theorem cubic_young (f : H) (hg : Gaussian g) (c : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    4*q*|third f g c| ≤ q^4 * second f g c + 3*J (c • f - g) := by
  have hu := linear_U c (-1) f g
  rw [neg_one_smul,← sub_eq_add_neg] at hu
  have hL := (cubic f g c).abs.const_mul (4*q)
  have hQ := (abs_square f g c).const_mul (q^4)
  have hJ := (finite (c • f - g)).const_mul (3:ℝ)
  have hi := integral_mono_ae hL (hQ.add hJ) (by
    filter_upwards [hu,hg.nonzero_ae] with p hp hn
    have he : rel f g c p * U g p = U (c • f - g) p := by
      rw [hp,rel,sub_mul,div_mul_cancel₀ _ hn,one_mul]
      erw [Complex.real_smul,neg_one_smul ℝ (U g p),sub_eq_add_neg]
    have h := weighted_cubic (rel f g c p) (U g p) hq
    rw [he] at h
    exact h)
  rw [integral_const_mul,integral_add' hQ hJ,integral_const_mul,integral_const_mul] at hi
  exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
    (by positivity : 0 ≤ 4*q)).trans hi

theorem cubic_of_second (hf : ‖f‖ = 1) (hg : Gaussian g) (hip : c * ⟪f,g⟫_ℝ = 1)
    (he : c^2 = 1+s) (hs : 0 < s) (hq : second f g c ≤ 4656/10000*s*constant) :
    |third f g c| ≤ √s*s*constant := by
  have hn := gauss_dist hg.unit hf (c := c) (by rw [real_inner_comm]; exact hip)
  rw [he,add_sub_cancel_left] at hn
  have hr : ‖c • f - g‖ = √s := by rw [← hn,Real.sqrt_sq (norm_nonneg _)]
  let q := (√s)^(1/3:ℝ)
  have hq0 : 0 < q := by unfold q; positivity
  have hq3 : q^3 = √s := root_cube (by positivity)
  have hq6 : q^6 = s := by rw [show (6:ℕ) = 3*2 from rfl,pow_mul,hq3,sq_sqrt hs.le]
  have hv := law.bound (c • f - g)
  rw [hr,← root_ten (sqrt_nonneg _)] at hv
  have hx : J (c • f - g) ≤ q^10 * ((115/100)*constant) :=
    hv.trans (mul_le_mul_of_nonneg_left coarse_value (by positivity))
  have hy := cubic_young f hg c hq0.le
  have ht := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ q^4)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*q)
  rw [← hq3,← hq6]
  rw [← hq6] at ht
  linarith only [hy,ht,hx,mul_nonneg (pow_nonneg hq0.le 10) constant_pos.le]

end Strichartz.Free.Gauss
