module

public import Strichartz.MultiplierCorrection
import all Strichartz.MultiplierCorrection
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity

import all Init.Data.Nat.Fold

@[expose] public section

/-! The original even multiplier and its polynomial bounds, separated
from the downstream replacement argument. All proofs are unchanged. -/
noncomputable section
namespace Strichartz.Schmidt.Replace

def evenMultiplier (v : ℝ) := 1/500+((50)*v^0*(1-v)^9 +
    (3744)*v^1*(1-v)^8 +
    (972864)*v^2*(1-v)^7 +
    (-6037164)*v^3*(1-v)^6 +
    (29608362)*v^4*(1-v)^5 +
    (-35732844)*v^5*(1-v)^4 +
    (24615948)*v^6*(1-v)^3 +
    (1256544)*v^7*(1-v)^2 +
    (658917)*v^8*(1-v)^1 +
    (110996)*v^9*(1-v)^0)/100000

private theorem basis_nonneg {v l h : ℝ} (hl : l ≤ v) (hh : v ≤ h) (i : ℕ) :
    0 ≤ (v-l)^i*(h-v)^(9-i) :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) _) (pow_nonneg (sub_nonneg.mpr hh) _)

set_option maxHeartbeats 1200000 in
theorem even_positive {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    1/500 ≤ evenMultiplier v := by
  unfold evenMultiplier
  rcases le_total v (1/2) with h|h
  · have b := basis_nonneg hv h
    linarith only [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9]
  · have b := basis_nonneg h hv'
    linarith only [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9]

set_option maxHeartbeats 1200000 in
theorem even_linear {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    evenMultiplier v ≤ 251/100000+28/25*v := by
  unfold evenMultiplier
  rcases le_total v (1/2) with h|h
  · have b := basis_nonneg hv h
    linarith only [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9]
  rcases le_total v (3/4) with h'|h'
  · have b := basis_nonneg h h'
    linarith only [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9]
  · have b := basis_nonneg h' hv'
    linarith only [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9]

set_option maxHeartbeats 1200000 in
theorem correction_bound {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    |correction v| ≤ 2 := by
  have hp : 0 ≤ 1-v := sub_nonneg.mpr hv'
  have hl : correction v+2 = (200000*v^0*(1-v)^9+1159848*v^1*(1-v)^8+10348704*v^2*(1-v)^7+4177236*v^3*(1-v)^6+42944454*v^4*(1-v)^5+15533406*v^5*(1-v)^4+23006088*v^6*(1-v)^3+8339904*v^7*(1-v)^2+2368620*v^8*(1-v)^1+275050*v^9*(1-v)^0)/100000 := by
    unfold correction
    ring
  have hu : 2-correction v = (200000*v^0*(1-v)^9+2440152*v^1*(1-v)^8+4051296*v^2*(1-v)^7+29422764*v^3*(1-v)^6+7455546*v^4*(1-v)^5+34866594*v^5*(1-v)^4+10593912*v^6*(1-v)^3+6060096*v^7*(1-v)^2+1231380*v^8*(1-v)^1+124950*v^9*(1-v)^0)/100000 := by
    unfold correction
    ring
  have h₁ : 0 ≤ correction v+2 := by rw [hl]; positivity
  have h₂ : 0 ≤ 2-correction v := by rw [hu]; positivity
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

set_option maxHeartbeats 1400000 in
theorem even_cubic {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    111/100*v^3+1/100000 ≤ evenMultiplier v := by
  unfold evenMultiplier
  rcases le_total v (1/2) with h|h
  · have b := basis_nonneg hv h
    linarith only [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9]
  rcases le_total v (3/4) with h'|h'
  · have b := basis_nonneg h h'
    linarith only [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9]
  rcases le_total v (7/8) with h''|h''
  · have b := basis_nonneg h' h''
    linarith only [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9]
  rcases le_total v (15/16) with h'''|h'''
  · have b := basis_nonneg h'' h'''
    linarith only [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9]
  · have b := basis_nonneg h''' hv'
    linarith only [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9]

end Strichartz.Schmidt.Replace
