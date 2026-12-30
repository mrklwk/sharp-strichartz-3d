module

public import Strichartz.SixAngularSpin
import all Strichartz.SixAngularSpin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The integral of a polynomial against a radial weight depends only
on its diagonal coefficients. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.Six

private theorem diag_sum (a b : ℕ) (F : ℕ → ℕ → ℂ) (h : ∀ i j, i ≠ j → F i j = 0) :
    ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), F i j =
      ∑ i ∈ range (min a b+1), F i i := by
  have hs : range (min a b+1) ⊆ range (a+1) := range_mono (by omega)
  rw [← sum_subset hs (f := fun i => ∑ j ∈ range (b+1), F i j) (by
    intro i hi hn
    apply sum_eq_zero
    intro j hj
    apply h
    simp only [mem_range] at hi hn hj
    omega)]
  apply sum_congr rfl
  intro i hi
  exact sum_eq_single_of_mem i (mem_range.mpr (by rw [mem_range] at hi; omega))
    (fun j _ hj => h i j (Ne.symm hj))

variable (a b : ℕ) (A : ℕ → ℕ → ℂ) {f : ℝ → ℂ} (hf : Measurable f)
  (hi : ∀ j ≤ a+b, Integrable (fun x : Plane₂ => (↑‖x‖:ℂ)^j * f (‖x‖^2/2)) V)

include hf hi in
theorem angular_sum :
    (∫ x : Plane₂, ∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
      A i j * (zeta x^i * conj (zeta x)^j * f (‖x‖^2/2)) ∂V) =
    ∑ i ∈ range (min a b+1), A i i *
      (∫ x : Plane₂, (↑‖x‖:ℂ)^(2*i) * f (‖x‖^2/2) ∂V) := by
  let G (i j : ℕ) (x : Plane₂) := A i j * (zeta x^i * conj (zeta x)^j * f (‖x‖^2/2))
  have hm (i) (hi' : i ∈ range (a+1)) (j) (hj : j ∈ range (b+1)) :
      Integrable (G i j) V :=
    (angular_integrable i j hf (hi _ (by simp only [mem_range] at hi' hj; omega))).const_mul _
  have hz (i j : ℕ) (hne : i ≠ j) : (∫ x, G i j x ∂V) = 0 := by
    rw [show (∫ x, G i j x ∂V) =
      A i j * (∫ x, zeta x^i * conj (zeta x)^j * f (‖x‖^2/2) ∂V)
      from integral_const_mul _ _,angular_zero hne,mul_zero]
  change (∫ x, ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), G i j x ∂V) = _
  rw [integral_finsetSum _ (fun i hi' => integrable_finsetSum _ (hm i hi'))]
  refine Eq.trans (sum_congr rfl (fun i hi' => integral_finsetSum _ (hm i hi'))) ?_
  rw [diag_sum a b _ hz]
  apply sum_congr rfl
  intro i _
  simp only [G,angular_diag]
  exact integral_const_mul _ _

end Strichartz.Free.Stability.Six
