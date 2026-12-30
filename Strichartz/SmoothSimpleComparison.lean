module

public import Strichartz.Certificates
import all Strichartz.Certificates

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # An interval comparison with one affine upper bound

Use the tangent at x = 2/5 to minorize x². The resulting upper bound
is affine in x. Its two endpoints are compared with the same affine
minorant of the cube root in the shifted variable u = t² − 9/25.
-/
noncomputable section
namespace Strichartz.Schmidt

private def tangentBound (s x : ℝ) :=
  1 - 42/31*s*x - 11/31*s^2*(4/5*x-4/25)

private def simpleUpper (s x : ℝ) :=
  (112867/300000)*(2*((1-1/8*(1+s))^2*tangentBound s x + s*x) +
    (1-1/8*(1+s))^2+s/3) + (141/5000)*(1+s)^2

private def simpleLower (y : ℝ) :=
  (999999/1000000)*y*((1-1/8)^2+141/5000)

private def rootLine (u : ℝ) := 11079/10000 + 6/25*u

private theorem simple_endpoints {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1/2) :
    (rootLine u)^3 ≤ 1+(u+9/25) ∧
    simpleUpper (u+9/25) 0 < simpleLower (rootLine u) ∧
    simpleUpper (u+9/25) (1/2) < simpleLower (rootLine u) := by
  have h (n : ℕ) := mul_nonneg (pow_nonneg hu n) (sub_nonneg.mpr hv)
  unfold simpleUpper simpleLower tangentBound rootLine
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [hu,pow_nonneg hu 2,pow_nonneg hu 3,pow_nonneg hu 4,h 1,h 2,h 3]

private theorem simple_affine (s x : ℝ) :
    simpleUpper s x = (1-2*x)*simpleUpper s 0 + 2*x*simpleUpper s (1/2) := by
  unfold simpleUpper tangentBound
  ring

theorem simple_comparison {t x X y : ℝ} (ht : 3/5 ≤ t) (ht' : t ≤ 23/25)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : y^3 = w t)
    (hd : X ≤ 1-42/31*t^2*x-11/31*(t^2*x)^2) :
    (112867/300000)*(2*((1-1/8*w t)^2*X+t^2*x)+(1-1/8*w t)^2+t^2/3) +
      (141/5000)*(w t)^2 < (999999/1000000)*y*((1-1/8)^2+141/5000) := by
  let u := t^2-9/25
  have hu : 0 ≤ u := by
    unfold u
    linarith only [pow_le_pow_left₀ (by norm_num) ht 2]
  have hv : u ≤ 1/2 := by
    unfold u
    linarith only [pow_le_pow_left₀ (by linarith only [ht]) ht' 2]
  obtain ⟨hroot,h₀,h₁⟩ := simple_endpoints hu hv
  have hs : u+9/25 = t^2 := sub_add_cancel _ _
  rw [hs] at hroot h₀ h₁
  have hline : rootLine u ≤ y :=
    (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp (hroot.trans_eq hy.symm)
  have hX : X ≤ tangentBound (t^2) x := by
    unfold tangentBound
    linarith only [hd,mul_nonneg (sq_nonneg (t^2)) (sq_nonneg (x-2/5))]
  have hmid : simpleUpper (t^2) x < simpleLower (rootLine u) := by
    rw [simple_affine]
    have ha : 0 ≤ 1-2*x := by linarith only [hx']
    have hb : 0 ≤ 2*x := by linarith only [hx]
    have hm := max_lt h₀ h₁
    have hl := mul_le_mul_of_nonneg_left
      (le_max_left (simpleUpper (t^2) 0) (simpleUpper (t^2) (1/2))) ha
    have hr := mul_le_mul_of_nonneg_left
      (le_max_right (simpleUpper (t^2) 0) (simpleUpper (t^2) (1/2))) hb
    linarith only [hm,hl,hr]
  unfold simpleUpper simpleLower at hmid
  unfold w
  linarith only [hmid,hline,mul_le_mul_of_nonneg_left hX (sq_nonneg (1-1/8*(1+t^2)))]

end Strichartz.Schmidt
