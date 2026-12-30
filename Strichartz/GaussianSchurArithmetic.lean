module

public import Strichartz.GaussianSchurTreeCheck
import all Strichartz.GaussianSchurTreeCheck
public import Strichartz.GaussianSchurConstants
import all Strichartz.GaussianSchurConstants
public import Strichartz.EndpointArithmeticSound
import all Strichartz.EndpointArithmeticSound

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Interpretation of the integer certificate scales. -/
noncomputable section
open Finset Real
namespace Strichartz.GaussianMoments.SchurTree
open Strichartz.Schmidt.Replace

def sample (i : ℕ) : ℝ := i/100
def lowerMass (i : ℕ) : ℝ := (sample i)^3-3*(sample i+1/100)/40000
def centerReal (i : ℕ) : ℝ := (centers i:ℝ)/100000000
def denominatorCoefficient (i j : ℕ) : ℝ :=
  (m j:ℝ)/coefficientDenominator+E*lowerMass i-kappa*(sample i)^2*((j:ℝ)/512)
def numeratorCoefficient (i j : ℕ) : ℝ :=
  (c j:ℝ)/coefficientDenominator-kappa*(sample i)^2*((j:ℝ)/512)-centerReal i

theorem denominator_scale (i j : ℕ) :
    (positiveDenominator i j:ℝ)/commonDenominator =
      (m j:ℝ)/coefficientDenominator+E*lowerMass i-
      ((kappaFloor+1:ℕ):ℝ)/constantScale*(sample i)^2*((j:ℝ)/512) := by
  unfold positiveDenominator lowerMass sample
  push_cast
  norm_num only [mScale,eScale,kScale,commonDenominator,coefficientDenominator,
    constantScale,E,Nat.cast_ofNat,Nat.cast_pow]
  ring

theorem numerator_scale (i j : ℕ) :
    (signedNumerator i j:ℝ)/commonDenominator =
      (c j:ℝ)/coefficientDenominator-(kappaFloor:ℝ)/constantScale*
        (sample i)^2*((j:ℝ)/512)-centerReal i := by
  unfold signedNumerator centerReal sample
  push_cast
  norm_num only [mScale,kScale,lScale,commonDenominator,coefficientDenominator,
    constantScale,Nat.cast_ofNat,Nat.cast_pow]
  ring

theorem numerator_lower_scale (i j : ℕ) :
    ((signedNumerator i j-(i:ℤ)^2*j*kScale):ℝ)/commonDenominator =
      (c j:ℝ)/coefficientDenominator-((kappaFloor+1:ℕ):ℝ)/constantScale*
        (sample i)^2*((j:ℝ)/512)-centerReal i := by
  push_cast
  rw [sub_div,numerator_scale]
  unfold sample
  norm_num only [kScale,commonDenominator,constantScale,Nat.cast_ofNat,Nat.cast_pow]
  ring

theorem denominator_lower (i j : ℕ) :
    (positiveDenominator i j:ℝ)/commonDenominator ≤ denominatorCoefficient i j := by
  rw [denominator_scale]
  unfold denominatorCoefficient
  have h := mul_le_mul_of_nonneg_right kappa_bounds.2
    (show 0 ≤ (sample i)^2*((j:ℝ)/512) by positivity)
  nlinarith only [h]

theorem numerator_between (i j : ℕ) :
    ((signedNumerator i j-(i:ℤ)^2*j*kScale):ℝ)/commonDenominator ≤ numeratorCoefficient i j ∧
    numeratorCoefficient i j ≤ (signedNumerator i j:ℝ)/commonDenominator := by
  rw [numerator_lower_scale,numerator_scale]
  unfold numeratorCoefficient
  have h₁ := mul_le_mul_of_nonneg_right kappa_bounds.1
    (show 0 ≤ (sample i)^2*((j:ℝ)/512) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right kappa_bounds.2
    (show 0 ≤ (sample i)^2*((j:ℝ)/512) by positivity)
  constructor <;> nlinarith only [h₁,h₂]

theorem square_interval {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    x^2 ≤ max (a^2) (b^2) := by
  by_cases hx : 0 ≤ x
  · exact (pow_le_pow_left₀ hx hb 2).trans (le_max_right _ _)
  · have h := pow_le_pow_left₀ (show 0 ≤ -x by linarith) (neg_le_neg ha) 2
    simpa only [neg_sq] using h.trans (le_max_left ((-a)^2) (b^2))

theorem numerator_square_bound (i j : ℕ) :
    (numeratorCoefficient i j)^2 ≤
      (max ((signedNumerator i j).natAbs^2)
        ((signedNumerator i j-(i:ℤ)^2*j*kScale).natAbs^2):ℕ)/
          (commonDenominator:ℝ)^2 := by
  have h := square_interval (numerator_between i j).1 (numerator_between i j).2
  have hL : (0:ℝ) < (commonDenominator:ℝ)^2 := by norm_num [commonDenominator]
  rw [div_pow,div_pow,max_div_div_right hL.le,max_comm] at h
  convert h using 1 <;>
    simp only [Nat.cast_max,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,sq_abs,
      Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

theorem term_check_sound {i j a : ℕ} (h : termCheck i j a = true) :
    0 < positiveDenominator i j ∧
    weights j*max ((signedNumerator i j).natAbs^2)
      ((signedNumerator i j-(i:ℤ)^2*j*kScale).natAbs^2)*quotientScale ≤
      a*Certificate.scale*(positiveDenominator i j).toNat*commonDenominator := by
  simpa only [termCheck,Bool.and_eq_true,decide_eq_true_eq] using h

end Strichartz.GaussianMoments.SchurTree
