module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import all Mathlib.Topology.Algebra.InfiniteSum.Real

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Cosine moments for the three-dimensional Gaussian quadratic form

The radial coefficient in degree 2n is 5/3 times the averaged power
of (3 + 2 cos θ)/5 of exponent 2n+1. The same integral with exponent
d+1 will give an upper bound in odd degree d.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Strichartz.Free.Gauss.Spectrum

/-- Generalized binomial coefficient with real upper index. -/
def bin (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => bin x j * (x-j)/(j+1:ℝ)

theorem bin_nonneg {j : ℕ} {x : ℝ} (h : (j:ℝ) ≤ x) : 0 ≤ bin x j := by
  induction j with
  | zero => simp [bin]
  | succ j ih =>
    push_cast at h
    have hj : (j:ℝ) ≤ x := by linarith
    exact div_nonneg (mul_nonneg (ih hj) (sub_nonneg.mpr hj)) (by positivity)

theorem bin_nat {n j : ℕ} (h : j ≤ n) : bin n j = ↑(n.choose j) := by
  induction j with
  | zero => simp [bin]
  | succ j ih =>
    have hj : j ≤ n := by omega
    rw [bin,ih hj,div_eq_iff (by positivity)]
    have hs := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n j)
    simpa only [Nat.cast_mul,Nat.cast_sub hj,Nat.cast_add,Nat.cast_one] using hs.symm

def cosMoment (k : ℕ) := π⁻¹ * ∫ t in (0:ℝ)..π, cos t ^ k

theorem cosMoment_zero : cosMoment 0 = 1 := by
  simp [cosMoment,pi_ne_zero]

theorem cosMoment_one : cosMoment 1 = 0 := by simp [cosMoment]

theorem cosMoment_step (k : ℕ) :
    cosMoment (k+2) = ((k:ℝ)+1)/(k+2) * cosMoment k := by
  unfold cosMoment
  rw [integral_cos_pow,Real.sin_pi,Real.sin_zero]
  ring

theorem cosMoment_odd (j : ℕ) : cosMoment (2*j+1) = 0 := by
  induction j with
  | zero => exact cosMoment_one
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega,cosMoment_step,ih,mul_zero]

theorem cosMoment_nonneg (k : ℕ) : 0 ≤ cosMoment k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [cosMoment_zero]; norm_num
  | one => rw [cosMoment_one]
  | more k hk _ => rw [cosMoment_step]; positivity

def I (k : ℕ) := π⁻¹ * ∫ t in (0:ℝ)..π, ((2/5:ℝ)*cos t+3/5)^k

theorem I_anti : Antitone I := by
  intro m n hmn
  unfold I
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t _
  exact pow_le_pow_of_le_one (by linarith only [neg_one_le_cos t])
    (by linarith only [cos_le_one t]) hmn

def term (k i : ℕ) : ℝ :=
  bin k i * cosMoment i * ((2/5:ℝ)^i * (3/5:ℝ)^(k-i))

theorem term_nonneg {k i : ℕ} (hi : i ≤ k) : 0 ≤ term k i :=
  mul_nonneg (mul_nonneg (bin_nonneg (by exact_mod_cast hi)) (cosMoment_nonneg _)) (by positivity)

theorem I_sum (k : ℕ) : I k = ∑ i ∈ range (k+1), term k i := by
  let f := fun (i : ℕ) (t : ℝ) =>
    ((2/5:ℝ)^i * (3/5:ℝ)^(k-i) * ↑(k.choose i)) * cos t^i
  have hf (i) : IntervalIntegrable (f i) volume 0 π :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  have he (t : ℝ) : ((2/5:ℝ)*cos t+3/5)^k = ∑ i ∈ range (k+1), f i t := by
    rw [add_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_pow]
    unfold f
    ring
  unfold I
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hf i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold f term cosMoment
  rw [intervalIntegral.integral_const_mul,bin_nat (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

theorem I_five : I 5 = 3/5 * (4656/10000:ℝ) := by
  have h₂ := cosMoment_step 0
  have h₃ := cosMoment_step 1
  have h₄ := cosMoment_step 2
  have h₅ := cosMoment_step 3
  norm_num [I_sum,Finset.sum_range_succ,term,bin,h₅,h₄,h₃,h₂,cosMoment_one,cosMoment_zero]

end Strichartz.Free.Gauss.Spectrum
