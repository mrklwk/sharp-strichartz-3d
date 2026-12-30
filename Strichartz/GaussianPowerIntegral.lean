module

public import Strichartz.GaussianMoments
import all Strichartz.GaussianMoments
public import Mathlib.MeasureTheory.Integral.Gamma
import all Mathlib.MeasureTheory.Integral.Gamma

import all Init.Data.Nat.Fold

@[expose] public section

/-! Exact polynomial moments against a Gaussian, in every degree. -/
noncomputable section
open Real MeasureTheory Set
open scoped Nat
namespace Strichartz.GaussianMoments

theorem power_integrable {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ => x^n * exp (-b*x^2)) := by
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq hb (show (-1:ℝ) < (n:ℝ) by
      have := Nat.cast_nonneg (α:=ℝ) n; linarith)

theorem even_power_integral {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (∫ x : ℝ, x^(2*k)*exp (-b*x^2)) =
      ((2*k-1)‼:ℝ)*√π/(2^k*b^k*√b) := by
  have hi := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(2*k:ℕ))
    (by norm_num) (by have := Nat.cast_nonneg (α:=ℝ) (2*k); linarith) hb
  simp only [rpow_natCast,rpow_two] at hi
  have he : (∫ x : ℝ, x^(2*k)*exp (-b*x^2)) =
      2*∫ x in Ioi (0:ℝ), x^(2*k)*exp (-b*x^2) := by
    calc
      _ = ∫ x : ℝ, |x|^(2*k)*exp (-b*|x|^2) := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [show |x|^(2*k) = x^(2*k) by rw [pow_mul,sq_abs,← pow_mul],sq_abs]
      _ = _ := integral_comp_abs (f:=fun x : ℝ => x^(2*k)*exp (-b*x^2))
  rw [he,hi]
  have hq : (((2*k:ℕ):ℝ)+1)/2 = (k:ℝ)+1/2 := by push_cast; ring
  have hq' : -(((2*k:ℕ):ℝ)+1)/2 = -((k:ℝ)+1/2) := by push_cast; ring
  rw [hq,hq',Real.Gamma_nat_add_half,Real.rpow_neg hb.le,Real.rpow_add hb,
    Real.rpow_natCast,← Real.sqrt_eq_rpow]
  ring

theorem odd_power_integral (b : ℝ) (k : ℕ) :
    (∫ x : ℝ, x^(2*k+1)*exp (-b*x^2)) = 0 := by
  have he := integral_neg_eq_self (fun x : ℝ => x^(2*k+1)*exp (-b*x^2)) volume
  have hf (x : ℝ) : (-x)^(2*k+1)*exp (-b*(-x)^2) = -(x^(2*k+1)*exp (-b*x^2)) := by
    simp only [pow_add,pow_mul,neg_sq,pow_one,mul_neg,neg_mul]
  simp_rw [hf,integral_neg] at he
  linarith only [he]

def powerMoment (b : ℝ) (n : ℕ) : ℝ :=
  if Even n then ((n-1)‼:ℝ)*√π/(2^(n/2)*b^(n/2)*√b) else 0

theorem power_integral {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∫ x : ℝ, x^n*exp (-b*x^2)) = powerMoment b n := by
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · simpa [powerMoment,← two_mul] using even_power_integral hb k
  · simpa [powerMoment] using odd_power_integral b k

end Strichartz.GaussianMoments
