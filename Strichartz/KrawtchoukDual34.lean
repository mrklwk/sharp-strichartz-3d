module
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic

/-! Binomial self-duality removes the denominators in the backward
Krawtchouk transform.  This file has no Strichartz or table dependencies. -/
@[expose] public section
noncomputable section
namespace Strichartz.Krawtchouk34
open Finset Polynomial

def gen (n i : ℕ) : ℤ[X] := (1-X)^i * (1+X)^(n-i)
def K (n i r : ℕ) : ℤ := (gen n i).coeff r

private theorem coeff_linear (n r : ℕ) (u v : ℤ) :
    ((C u * X + C v)^n).coeff r = u^r * v^(n-r) * n.choose r := by
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C,
    coeff_C_mul_X_pow]
  rw [sum_eq_single r]
  · simp
  · intro i _ h
    simp [h.symm]
  · simp only [mem_range, not_lt]
    intro h
    rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero]

private theorem generating (n : ℕ) (y : ℤ) :
    (∑ i ∈ range (n+1), C ((n.choose i:ℤ)*y^i) * gen n i) =
      (C (1-y)*X+C (1+y))^n := by
  have he : C (1-y)*X+C (1+y) = C y*(1-X)+(1+X) := by
    rw [map_sub, map_add, map_one]
    ring
  rw [he, add_pow]
  apply sum_congr rfl
  intro i _
  simp only [gen, map_mul, map_pow, map_natCast, mul_pow]
  ring

theorem dual (n i r : ℕ) (hi : i ≤ n) :
    (n.choose i:ℤ) * K n i r = (n.choose r:ℤ) * K n r i := by
  have he : (∑ j ∈ range (n+1), C ((n.choose j:ℤ)*K n j r)*X^j) =
      C (n.choose r:ℤ)*gen n r := by
    apply Polynomial.funext
    intro y
    have h := congrArg (lcoeff ℤ r) (generating n y)
    rw [map_sum] at h
    simp only [lcoeff_apply, coeff_C_mul, coeff_linear] at h
    rw [← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X,
      gen, eval_sub, eval_add, eval_one]
    simpa only [K, mul_assoc, mul_comm, mul_left_comm] using h
  have h := congrArg (lcoeff ℤ i) he
  rw [map_sum] at h
  simp only [lcoeff_apply, coeff_C_mul] at h
  simpa [K, hi] using h

theorem weighted_product (a b i j r : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    (a.choose i * b.choose j:ℤ) * K a i r * K b j r =
      (a.choose r * b.choose r:ℤ) * K a r i * K b r j := by
  calc
    _ = ((a.choose i:ℤ)*K a i r)*((b.choose j:ℤ)*K b j r) := by ring
    _ = _ := by rw [dual a i r hi, dual b j r hj]; ring

#print axioms dual
#print axioms weighted_product
end Strichartz.Krawtchouk34
