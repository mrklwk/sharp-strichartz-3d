module

public import Strichartz.SixRadialGamma
import all Strichartz.SixRadialGamma

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Radial Gaussian amplitudes

Write k = n + 3, so the relative Gaussian has squared radial
density with shape n + 2. Integrating in a against da/(2a²)
lowers the shape by one.
-/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.Six.Radial

def window (n : ℕ) (A B a s : ℝ) :=
  √((2*a)^(n+2)*s^(n+1) / ((n+1).factorial:ℝ)) * Real.exp (-(a*s)) *
    (A+B*(2*a*s))

theorem window_cont (n : ℕ) (A B : ℝ) :
    Continuous (fun p : ℝ × ℝ => window n A B p.1 p.2) := by
  unfold window
  fun_prop

variable (n : ℕ) (A B : ℝ) {a s : ℝ}

theorem window_sq (ha : 0 < a) (hs : 0 < s) :
    window n A B a s ^ 2 =
      (2*a / ((n+1).factorial:ℝ)) * gammaWeight (n+1) A B (2*a*s) := by
  rw [window,mul_pow,mul_pow,sq_sqrt (by positivity),← Real.exp_natCast_mul,gammaWeight,shape,
    show (↑(2:ℕ):ℝ) * -(a*s) = -(2*a*s) by push_cast; ring,
    mul_pow (2*a) s,pow_succ (2*a) (n+1)]
  ring

theorem window_sq_div (ha : 0 < a) (hs : 0 < s) :
    window n A B a s ^ 2 / (2*a^2) =
      (2*s / ((n+1).factorial:ℝ)) * gammaWeight n A B (2*s*a) := by
  rw [window_sq n A B ha hs,gammaWeight,gammaWeight,shape,shape,
    show 2*s*a = 2*a*s by ring,pow_succ]
  field_simp

theorem window_s (ha : 0 < a) :
    Integrable (fun s => window n A B a s ^ 2) halfLine ∧
      (∫ s, window n A B a s ^ 2 ∂halfLine) = factor (n+1) A B := by
  have hq : 0 < 2*a := by positivity
  have he : (fun s => window n A B a s ^ 2) =ᵐ[halfLine] fun s =>
      (2*a / ((n+1).factorial:ℝ)) * gammaWeight (n+1) A B (2*a*s) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs => window_sq n A B ha hs
  refine ⟨((gamma_scaled_integrable (n+1) A B hq).const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,gamma_scaled _ _ _ hq]
  field_simp

theorem window_a (hs : 0 < s) :
    Integrable (fun a => window n A B a s ^ 2 / (2*a^2)) halfLine ∧
      (∫ a, window n A B a s ^ 2 / (2*a^2) ∂halfLine) =
      factor n A B / ((n:ℝ)+1) := by
  have hq : 0 < 2*s := by positivity
  have he : (fun a => window n A B a s ^ 2 / (2*a^2)) =ᵐ[halfLine] fun a =>
      (2*s / ((n+1).factorial:ℝ)) * gammaWeight n A B (2*s*a) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun a ha => window_sq_div n A B ha hs
  refine ⟨((gamma_scaled_integrable n A B hq).const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,gamma_scaled _ _ _ hq,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

theorem window_mem (ha : 0 < a) :
    MemLp (fun s => (window n A B a s:ℂ)) 2 halfLine := by
  have hc : Continuous (fun s => (window n A B a s:ℂ)) := by unfold window; fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact (window_s n A B ha).1

end Strichartz.Free.Six.Radial
