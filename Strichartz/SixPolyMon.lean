module

public import Strichartz.SixPower
import all Strichartz.SixPower

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Complex monomials times a fixed Gaussian character -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.Six

def zeta (x : Plane₂) : ℂ := (x.ofLp.1:ℂ) + Complex.I*(x.ofLp.2:ℂ)

theorem zeta_continuous : Continuous zeta := by unfold zeta; fun_prop

theorem norm_zeta (x : Plane₂) : ‖zeta x‖ = ‖x‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x
  simp only [Real.norm_eq_abs,sq_abs] at h
  erw [zeta,mul_comm,Complex.norm_add_mul_I,← h,sqrt_sq (norm_nonneg _)]

theorem probe_norm (b : Phase) :
    ∀ᵐ x ∂V, ‖probe b x‖ = Real.exp (-‖x‖^2) := by
  filter_upwards [probe_ae b] with x hx
  rw [hx,gaussianChar,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (collisionWeight_pos _),collisionWeight_momentum]

/-- The extra exponential factor dominates both polynomial powers and
the absolute series for a linear phase. -/
theorem gaussian_exp_mem (c : ℝ) :
    MemLp (fun x : Plane₂ => Real.exp (c*‖x‖-‖x‖^2)) 2 V := by
  have he : Integrable (fun x : Plane₂ => Real.exp (-(1:ℝ)*‖x‖^2)) := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm zero_lt_one]
    positivity
  refine (memLp_two_iff_integrable_sq_norm
    (show Continuous (fun x : Plane₂ => Real.exp (c*‖x‖-‖x‖^2)) by fun_prop).aestronglyMeasurable).mpr ?_
  refine (he.const_mul (Real.exp (c^2))).mono'
    (show Continuous (fun x : Plane₂ => ‖Real.exp (c*‖x‖-‖x‖^2)‖^2) by fun_prop).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (exp_pos _).le,sq,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith [sq_nonneg (c-‖x‖)]

theorem mon_mem (b : Phase) (a d : ℕ) :
    MemLp (fun x => zeta x ^ a * conj (zeta x) ^ d * probe b x) 2 V := by
  have hc : Continuous (fun x => zeta x ^ a * conj (zeta x) ^ d) :=
    (zeta_continuous.pow a).mul ((Complex.continuous_conj.comp zeta_continuous).pow d)
  apply ((gaussian_exp_mem 1).const_mul ((a+d).factorial:ℝ)).mono'
    (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (probe b)))
  filter_upwards [probe_norm b] with x hx
  simp only [Pi.mul_apply,norm_mul,norm_pow,Complex.norm_conj,norm_zeta,hx,← pow_add,
    one_mul,sub_eq_add_neg,Real.exp_add]
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < (a+d).factorial)).mp
    (Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) (a+d))
  rw [← mul_assoc,mul_comm ((a+d).factorial:ℝ)]
  exact mul_le_mul_of_nonneg_right hh (exp_pos _).le

def mon (b : Phase) (a d : ℕ) : PlaneH := (mon_mem b a d).toLp _

theorem mon_ae (b : Phase) (a d : ℕ) :
    ∀ᵐ x ∂V, mon b a d x = zeta x ^ a * conj (zeta x) ^ d * probe b x :=
  (mon_mem b a d).coeFn_toLp

theorem mon_zero (b : Phase) : mon b 0 0 = probe b := by
  apply Lp.ext
  filter_upwards [mon_ae b 0 0] with x hx
  simpa using hx

end Strichartz.Free.Stability.Six
