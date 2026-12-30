module

public import Strichartz.GaussianMoments
import all Strichartz.GaussianMoments
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import all Mathlib.Algebra.Order.BigOperators.Ring.Finset

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Gaussian integration of the positive Bernstein Schur bound. -/
noncomputable section
open Finset Real MeasureTheory
namespace Strichartz.GaussianMoments

/-- A weighted quotient estimate allowing zero weights. -/
theorem quotient_bound {ι : Type*} (I : Finset ι) (w p d : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hp : ∀ i ∈ I, 0 < p i)
    (hP : 0 < ∑ i ∈ I, w i*p i) :
    (∑ i ∈ I, w i*d i)^2/(∑ i ∈ I, w i*p i) ≤ ∑ i ∈ I, w i*(d i)^2/p i := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (r:=fun i => w i*d i) (f:=fun i => w i*p i) (g:=fun i => w i*(d i)^2/p i)
    (fun i hi => mul_nonneg (hw i hi) (hp i hi).le)
    (fun i hi => div_nonneg (mul_nonneg (hw i hi) (sq_nonneg _)) (hp i hi).le)
    (fun i hi => le_of_eq (by field_simp [(hp i hi).ne']))
  apply (div_le_iff₀ hP).mpr
  simpa only [mul_comm] using h

def polynomial (n : ℕ) (a : ℕ → ℝ) (v : ℝ) := ∑ j ∈ range (n+1), basis n j v*a j

theorem polynomial_positive (n : ℕ) (p : ℕ → ℝ)
    (hp : ∀ j ≤ n, 0 < p j) (x : ℝ) : 0 < polynomial n p (coordinate x) := by
  apply sum_pos'
  · intro j hj
    exact mul_nonneg (basis_nonneg (coordinate_pos x).le (coordinate_le_one x) n j)
      (hp j (Nat.le_of_lt_succ (mem_range.mp hj))).le
  · refine ⟨n,mem_range.mpr (Nat.lt_succ_self n),?_⟩
    have hb : 0 < basis n n (coordinate x) := by
      simp only [basis,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,pow_zero,mul_one]
      exact pow_pos (coordinate_pos x) n
    exact mul_pos hb (hp n le_rfl)

theorem polynomial_integrable (n : ℕ) (a : ℕ → ℝ) :
    Integrable (fun x => density x*polynomial n a (coordinate x)) := by
  unfold polynomial
  simp_rw [mul_sum]
  apply integrable_finsetSum
  intro j hj
  convert (basis_integrable n j).mul_const (a j) using 1
  funext x
  ring

theorem polynomial_average (n : ℕ) (a : ℕ → ℝ) :
    average (fun x => polynomial n a (coordinate x)) = ∑ j ∈ range (n+1), weight n j*a j := by
  unfold average polynomial
  simp_rw [mul_sum]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro j hj
    simp_rw [← mul_assoc,integral_mul_const]
    rfl
  · intro j hj
    convert (basis_integrable n j).mul_const (a j) using 1
    funext x
    ring

/-- A finite sum with the exact Gaussian Bernstein weights bounds the
integral of the quotient on the whole line. -/
theorem integrated_quotient (n : ℕ) (p d : ℕ → ℝ)
    (hp : ∀ j ≤ n, 0 < p j) :
    average (fun x => (polynomial n d (coordinate x))^2/polynomial n p (coordinate x)) ≤
      ∑ j ∈ range (n+1), weight n j*(d j)^2/p j := by
  let a := fun j => (d j)^2/p j
  have hpoint (x : ℝ) : (polynomial n d (coordinate x))^2/polynomial n p (coordinate x) ≤
      polynomial n a (coordinate x) := by
    simpa [polynomial,a,mul_div_assoc] using quotient_bound (range (n+1))
      (fun j => basis n j (coordinate x)) p d
      (fun j _ => basis_nonneg (coordinate_pos x).le (coordinate_le_one x) n j)
      (fun j hj => hp j (Nat.le_of_lt_succ (mem_range.mp hj))) (polynomial_positive n p hp x)
  have hi := polynomial_integrable n a
  have hc : Continuous (fun x => density x *
      ((polynomial n d (coordinate x))^2/polynomial n p (coordinate x))) := by
    apply Continuous.mul
    · unfold density
      fun_prop
    · apply Continuous.div
      · unfold polynomial basis coordinate
        fun_prop
      · unfold polynomial basis coordinate
        fun_prop
      · exact fun x => (polynomial_positive n p hp x).ne'
  have hlow (x : ℝ) : 0 ≤ density x *
      ((polynomial n d (coordinate x))^2/polynomial n p (coordinate x)) :=
    mul_nonneg (density_pos x).le (div_nonneg (sq_nonneg _) (polynomial_positive n p hp x).le)
  have hdom (x : ℝ) : density x *
      ((polynomial n d (coordinate x))^2/polynomial n p (coordinate x)) ≤
      density x*polynomial n a (coordinate x) :=
    mul_le_mul_of_nonneg_left (hpoint x) (density_pos x).le
  have hq := hi.mono_nonneg hc.aestronglyMeasurable
    (Filter.Eventually.of_forall hlow) (Filter.Eventually.of_forall hdom)
  have h := integral_mono hq hi hdom
  change average (fun x => polynomial n d (coordinate x)^2 / polynomial n p (coordinate x)) ≤
    average (fun x => polynomial n a (coordinate x)) at h
  rw [polynomial_average] at h
  simpa only [a,mul_div_assoc] using h

end Strichartz.GaussianMoments
