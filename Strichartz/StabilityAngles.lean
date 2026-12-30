module

public import Strichartz.StabilitySlots
import all Strichartz.StabilitySlots
public import Strichartz.StabilitySmall
import all Strichartz.StabilitySmall

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Angular coefficient extraction for (24). The real part of the
oscillatory product can be averaged over the half-circle. -/
noncomputable section
open Real MeasureTheory Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Stability

def phase (t : ℝ) := Complex.exp (t * Complex.I)
def osc (a b : ℕ) (r u v t : ℝ) :=
  ((r:ℂ)^(a+b) * ((1+(u:ℂ)*phase t)^a * (1-(v:ℂ)*conj (phase t))^b)).re
def angular (a b : ℕ) (r w : ℝ) :=
  r^(a+b) * ∑ j ∈ range (b+1), (a.choose j : ℝ) * (b.choose j : ℝ) * (-w)^j

private theorem phase_pair (t : ℝ) (j k : ℕ) :
    (phase t ^ j * conj (phase t)^k).re = cos (((j:ℝ)-k)*t) := by
  rw [phase,← Complex.exp_conj,← Complex.exp_natCast_mul,← Complex.exp_natCast_mul,
    ← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  rw [show (j:ℂ)*((t:ℂ)*Complex.I) + k*((t:ℂ)* -Complex.I) =
      (((j:ℝ)-k)*t:ℝ)*Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

private theorem phase_avg (j k : ℕ) :
    average (fun t => cos (((j:ℝ)-k)*t)) = if j = k then 1 else 0 := by
  by_cases h : j = k
  · simp [h,average,pi_ne_zero]
  rw [if_neg h,average]
  let c := (j:ℝ)-k
  have hc : c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hd (t : ℝ) : HasDerivAt (fun s => sin (c*s)/c) (cos (c*t)) t := by
    simpa only [mul_one,mul_div_cancel_right₀ _ hc] using
      (((hasDerivAt_id' t).const_mul c).sin.div_const c)
  have he : sin (c*π) = 0 := by
    simpa only [c,Int.cast_sub,Int.cast_natCast] using sin_int_mul_pi ((j:ℤ)-k)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (Continuous.intervalIntegrable (by fun_prop) _ _),he]
  simp

private def coeff (a j : ℕ) (u : ℝ) := (a.choose j : ℝ)*u^j

private theorem osc_expand (a b : ℕ) (r u v t : ℝ) :
    osc a b r u v t = ∑ j ∈ range (b+1), ∑ k ∈ range (a+1),
      (r^(a+b) * (coeff a k u * coeff b j (-v))) * cos (((k:ℝ)-j)*t) := by
  have he (y : ℝ) (w : ℂ) (n : ℕ) : (1+(y:ℂ)*w)^n =
      ∑ j ∈ range (n+1), (coeff n j y:ℂ) * w^j := by
    rw [add_comm,add_pow]
    refine sum_congr rfl fun j _ => ?_
    unfold coeff
    push_cast
    rw [one_pow,mul_pow]
    ring
  rw [osc,sub_eq_add_neg,← neg_mul,← Complex.ofReal_neg,he,he,Finset.mul_sum,Finset.mul_sum,
    Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← phase_pair,← Complex.re_ofReal_mul]
  push_cast
  congr 1
  ring

theorem angle_identity {a b : ℕ} (h : b ≤ a) (r u v : ℝ) :
    average (osc a b r u v) = angular a b r (u*v) := by
  let T := fun j k : ℕ => r^(a+b) * (coeff a k u * coeff b j (-v))
  let f := fun j k (t : ℝ) => T j k * cos (((k:ℝ)-j)*t)
  have hi (j k) : IntervalIntegrable (f j k) volume 0 π :=
    Continuous.intervalIntegrable (by unfold f;fun_prop) _ _
  have he : osc a b r u v = fun t =>
      ∑ j ∈ range (b+1), ∑ k ∈ range (a+1), f j k t := funext (osc_expand _ _ _ _ _)
  rw [he,average,intervalIntegral.integral_finsetSum (fun j _ =>
      (show IntervalIntegrable (fun t => ∑ k ∈ range (a+1),f j k t) volume 0 π from
        Continuous.intervalIntegrable (by unfold f;fun_prop) _ _)),Finset.mul_sum,angular,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [intervalIntegral.integral_finsetSum (fun k _ => hi j k),Finset.mul_sum]
  have hterm (k : ℕ) :
      π⁻¹ * (∫ t in (0:ℝ)..π, f j k t) = T j k * (if k = j then 1 else 0) := by
    unfold f
    rw [intervalIntegral.integral_const_mul,← phase_avg,average]
    ring
  simp_rw [hterm]
  have hj' : j ∈ range (a+1) := by simp only [mem_range] at *; omega
  rw [sum_eq_single_of_mem j hj']
  · rw [if_pos rfl,mul_one]
    unfold T coeff
    rw [mul_mul_mul_comm _ (u^j),← mul_pow]
    ring
  · intro k _ hk
    rw [if_neg hk,mul_zero]

end Strichartz.Free.Stability
