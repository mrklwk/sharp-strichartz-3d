module

public import Strichartz.MultiplierLarge
import all Strichartz.MultiplierLarge
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import all Mathlib.Algebra.Order.BigOperators.Ring.Finset

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A finite weighted Schur bound. It applies to positive Bernstein
coefficients and permits integration after bounding each quotient. -/
noncomputable section
open Finset Real
namespace Strichartz.Schmidt.Replace

variable {ι : Type*} {I : Finset ι} {w p d : ι → ℝ}

private theorem root_product {w p : ℝ} (hw : 0 ≤ w) (hp : 0 < p) :
    √(w/p)*√(w*p) = w := by
  rw [← Real.sqrt_mul (div_nonneg hw hp.le)]
  have he : w/p*(w*p) = w^2 := by field_simp
  rw [he,Real.sqrt_sq hw]

theorem finite_schur (hw : ∀ i ∈ I, 0 ≤ w i) (hp : ∀ i ∈ I, 0 < p i) :
    (∑ i ∈ I, w i*d i)^2 ≤
      (∑ i ∈ I, w i*p i)*(∑ i ∈ I, w i*(d i)^2/p i) := by
  have h := sum_mul_sq_le_sq_mul_sq I
    (fun i => d i*√(w i/p i)) (fun i => √(w i*p i))
  have he : (∑ i ∈ I, (d i*√(w i/p i))*√(w i*p i)) = ∑ i ∈ I, w i*d i := by
    apply sum_congr rfl
    intro i hi
    rw [mul_assoc,root_product (hw i hi) (hp i hi),mul_comm]
  have h₁ : (∑ i ∈ I, (d i*√(w i/p i))^2) = ∑ i ∈ I, w i*(d i)^2/p i := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (div_nonneg (hw i hi) (hp i hi).le)]
    ring
  have h₂ : (∑ i ∈ I, (√(w i*p i))^2) = ∑ i ∈ I, w i*p i := by
    apply sum_congr rfl
    intro i hi
    exact Real.sq_sqrt (mul_nonneg (hw i hi) (hp i hi).le)
  rw [he,h₁,h₂] at h
  simpa only [mul_comm] using h

theorem finite_quotient (hw : ∀ i ∈ I, 0 ≤ w i) (hp : ∀ i ∈ I, 0 < p i)
    (hP : 0 < ∑ i ∈ I, w i*p i) :
    (∑ i ∈ I, w i*d i)^2/(∑ i ∈ I, w i*p i) ≤ ∑ i ∈ I, w i*(d i)^2/p i := by
  apply (div_le_iff₀ hP).mpr
  simpa only [mul_comm] using finite_schur hw hp (d:=d)

end Strichartz.Schmidt.Replace
