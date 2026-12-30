module

public import Strichartz.StabilityModuli
import all Strichartz.StabilityModuli
public import Mathlib.Tactic.IntervalCases
import all Mathlib.Tactic.IntervalCases

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The beta moments of the radial coordinate in dimensions 3 through 5. -/
noncomputable section
open Real MeasureTheory Finset
namespace Strichartz.Free.Stability

def density (k : ℕ) (t : ℝ) := ((k:ℝ)-2)*(1-t)^(k-3)

private theorem choose_step (p j : ℕ) :
    ((p+1+j).choose j:ℝ) = ((p+j).choose j:ℝ)*((p:ℝ)+j+1)/(p+1:ℝ) := by
  rw [eq_div_iff (by positivity)]
  have h := Nat.choose_mul_succ_eq (p+j) j
  rw [show p+j+1-j = p+1 by omega,show p+j+1 = p+1+j by omega] at h
  have ht := congrArg (Nat.cast (R := ℝ)) h
  push_cast at ht
  linarith only [ht]

theorem radial_moment {k : ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ 5) (j : ℕ) :
    (∫ t in (0:ℝ)..1, density k t * t^j) = 1/((k-2+j).choose j:ℝ) := by
  have hj (p : ℕ) : (∫ t in (0:ℝ)..1, t^p) = 1/((p:ℝ)+1) := by
    rw [integral_pow]
    simp
  have hi (p : ℕ) : IntervalIntegrable (fun t => t^p) volume (0:ℝ) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h0 : ((0+j).choose j:ℝ) = 1 := by simp
  have h1 : ((1+j).choose j:ℝ) = (j:ℝ)+1 := by
    rw [choose_step 0 j,h0]
    ring
  have h2 : ((2+j).choose j:ℝ) = ((j:ℝ)+1)*(j+2)/2 := by
    rw [choose_step 1 j,h1]
    push_cast
    ring
  have h3 : ((3+j).choose j:ℝ) = ((j:ℝ)+1)*(j+2)*(j+3)/6 := by
    rw [choose_step 2 j,h2]
    push_cast
    ring
  interval_cases k
  · have he (t : ℝ) : density 3 t * t^j = t^j := by norm_num [density]
    simp_rw [he]
    rw [hj,h1]
  · have he (t : ℝ) : density 4 t * t^j = 2*(t^j-t^(j+1)) := by
      norm_num [density,pow_succ]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hi _) (hi _),hj,hj,h2]
    push_cast
    field_simp
    ring
  · have he (t : ℝ) : density 5 t * t^j = 3*(t^j-2*t^(j+1)+t^(j+2)) := by
      norm_num [density,pow_succ]
      ring
    simp_rw [he]
    have hi' : IntervalIntegrable (fun t => 2*t^(j+1)) volume (0:ℝ) 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi'' : IntervalIntegrable (fun t => t^j-2*t^(j+1)) volume (0:ℝ) 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi'' (hi _),
      intervalIntegral.integral_sub (hi _) hi',intervalIntegral.integral_const_mul,hj,hj,hj,h3]
    push_cast
    field_simp
    ring

theorem radial_identity {k : ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ 5) (a b : ℕ) :
    (∫ t in (0:ℝ)..1, density k t * angular a b (-1/k) (((k:ℝ)^2-1)*t)) =
      (slotEntry k (a+b) b:ℝ) := by
  let T := fun j => (-1/(k:ℝ))^(a+b) * ((a.choose j : ℝ) * (b.choose j : ℝ) * (1-(k:ℝ)^2)^j)
  let f := fun j (t : ℝ) => T j * (density k t * t^j)
  have hi (j) : IntervalIntegrable (f j) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold f density; fun_prop) _ _
  have he (t : ℝ) : density k t * angular a b (-1/k) (((k:ℝ)^2-1)*t) =
      ∑ j ∈ range (b+1), f j t := by
    rw [angular,Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold f T
    rw [← neg_mul,neg_sub,mul_pow]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j),slotEntry,Nat.add_sub_cancel]
  push_cast
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold f T
  rw [intervalIntegral.integral_const_mul,radial_moment h₁ h₂]
  ring

end Strichartz.Free.Stability
