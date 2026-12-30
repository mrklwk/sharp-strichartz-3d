module

public import Strichartz.SixAngularSum
import all Strichartz.SixAngularSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Shifted complex monomials against a radial weight. The surviving
coefficients are products of the two binomial coefficients. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.Six

variable (a b : ℕ) (u v : ℂ)

private def shiftCoeff (i j : ℕ) : ℂ :=
  (a.choose i:ℂ)*(b.choose j:ℂ)*u^(a-i)*conj u^(b-j)*v^i*conj v^j

private theorem shift_expand (w z : ℂ) :
    (u+v*z)^a * conj (u+v*z)^b * w =
    ∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
      shiftCoeff a b u v i j * (z^i * conj z^j * w) := by
  rw [map_add,map_mul,add_comm u,add_comm (conj u),add_pow,add_pow,sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [shiftCoeff,mul_pow]
  ring

variable {f : ℝ → ℂ} (hf : Measurable f)
  (hi : ∀ j ≤ a+b, Integrable (fun x : Plane₂ => (↑‖x‖:ℂ)^j * f (‖x‖^2/2)) V)

include hf hi in
theorem angular_moment_integrable :
    Integrable (fun x : Plane₂ => (u+v*zeta x)^a * conj (u+v*zeta x)^b * f (‖x‖^2/2)) V := by
  simp_rw [shift_expand]
  apply integrable_finsetSum
  intro i hi'
  apply integrable_finsetSum
  intro j hj
  exact (angular_integrable i j hf (hi _ (by simp only [mem_range] at hi' hj; omega))).const_mul _

include hf hi in
theorem angular_moment :
    (∫ x : Plane₂, (u+v*zeta x)^a * conj (u+v*zeta x)^b * f (‖x‖^2/2) ∂V) =
      ∑ j ∈ range (min a b+1),
        ((a.choose j:ℂ)*(b.choose j:ℂ)*u^(a-j)*conj u^(b-j)*(v*conj v)^j) *
        (∫ x : Plane₂, (↑‖x‖:ℂ)^(2*j) * f (‖x‖^2/2) ∂V) := by
  simp_rw [shift_expand]
  rw [angular_sum a b (shiftCoeff a b u v) hf hi]
  apply sum_congr rfl
  intro j _
  rw [shiftCoeff,mul_pow,mul_assoc _ (v^j) _]

end Strichartz.Free.Stability.Six
