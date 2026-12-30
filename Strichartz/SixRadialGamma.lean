module

public import Strichartz.LineFockFourier
import all Strichartz.LineFockFourier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Gamma moments of the radial frame

The angular multiplier on the relative radial variable is affine
in x = 2as. A single identity evaluates every real affine multiplier.
-/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.Six.Radial

abbrev halfLine : Measure ℝ := volume.restrict (Ioi 0)
abbrev RadialH := Lp ℂ 2 halfLine

def shape (n : ℕ) (x : ℝ) := Real.exp (-x) * x^n

def gammaWeight (n : ℕ) (A B x : ℝ) := shape n x * (A+B*x)^2

def factor (n : ℕ) (A B : ℝ) := (A+((n:ℝ)+1)*B)^2 + ((n:ℝ)+1)*B^2

theorem shape_integral (n : ℕ) : (∫ x, shape n x ∂halfLine) = (n.factorial:ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial,Real.Gamma_eq_integral (by positivity)]
  simp only [shape,add_sub_cancel_right,Real.rpow_natCast,halfLine]

theorem shape_integrable (n : ℕ) : Integrable (shape n) halfLine :=
  Integrable.of_integral_ne_zero ((shape_integral n).trans_ne
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'))

theorem gamma_integral (n : ℕ) (A B : ℝ) :
    (∫ x, gammaWeight n A B x ∂halfLine) = factor n A B * n.factorial := by
  have he : gammaWeight n A B = (fun x => A^2 * shape n x + 2*A*B * shape (n+1) x +
      B^2 * shape (n+2) x) := by
    ext x
    simp only [gammaWeight,shape,pow_succ]
    ring
  have h₁ := (shape_integrable n).const_mul (A^2)
  have h₂ := (shape_integrable (n+1)).const_mul (2*A*B)
  have h₃ := (shape_integrable (n+2)).const_mul (B^2)
  rw [he]
  erw [integral_add (h₁.add h₂) h₃,integral_add h₁ h₂]
  simp only [integral_const_mul,shape_integral,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,factor]
  ring

theorem gamma_scaled (n : ℕ) (A B : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫ x, gammaWeight n A B (q*x) ∂halfLine) = q⁻¹ * (factor n A B * n.factorial) := by
  rw [← gamma_integral,halfLine,integral_comp_mul_left_Ioi _ _ hq,mul_zero,smul_eq_mul]

theorem gamma_scaled_integrable (n : ℕ) (A B : ℝ) {q : ℝ} (hq : 0 < q) :
    Integrable (fun x => gammaWeight n A B (q*x)) halfLine := by
  by_cases hb : B = 0
  · by_cases ha : A = 0
    · simp [gammaWeight,hb,ha]
    · apply Integrable.of_integral_ne_zero
      rw [gamma_scaled _ _ _ hq,factor,hb]
      simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  · apply Integrable.of_integral_ne_zero
    rw [gamma_scaled _ _ _ hq,factor]
    positivity

end Strichartz.Free.Six.Radial
