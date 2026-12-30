module

public import Strichartz.SphHeat
import all Strichartz.SphHeat

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The middle coefficient of a quadratic power

In the d-th power of a quadratic, the terms contributing to the
middle coefficient use equally many quadratic and constant factors.
Their two signs cancel, giving the radial sum in the cubic kernel.
-/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Zonal
namespace Extraction

def coeff (d : ℕ) := (Polynomial.lcoeff ℝ d).comp recover.choose

open Polynomial in
theorem monomial (d i : ℕ) (c : ℝ) :
    coeff d (fun t => c * t^i) = if i = d then c else 0 := by
  have h (p : ℝ[X]) : coeff d (fun t => p.eval t) = p.coeff d := by
    change (lcoeff ℝ d) ((recover.choose ∘ₗ realize) p) = _
    rw [recover.choose_spec]
    rfl
  have he := h (C c * X^i)
  simpa only [eval_mul,eval_C,eval_pow,eval_X,coeff_C_mul,coeff_X_pow,
    mul_ite,mul_one,mul_zero,eq_comm] using he

private theorem split_power (a b : ℝ) (d : ℕ) :
    (a+b)^d / (d.factorial:ℝ) = ∑ i ∈ range (d+1),
      (a^i / (i.factorial:ℝ)) * (b^(d-i) / ((d-i).factorial:ℝ)) := by
  rw [add_pow,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have h : (d.choose i : ℝ) * i.factorial * (d-i).factorial = d.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hi)
  field_simp
  linear_combination (a^i * b^(d-i)) * h

private def term (d j k : ℕ) (x y z : ℝ) :=
  ((-y)^j / (j.factorial:ℝ)) * (x^k / (k.factorial:ℝ)) *
    ((-z)^(d-j-k) / ((d-j-k).factorial:ℝ))

private theorem power_expand (d : ℕ) (x y z : ℝ) :
    (fun t : ℝ => (-y*t^2 + (x*t + -z))^d / (d.factorial:ℝ)) =
      ∑ j ∈ range (d+1), ∑ k ∈ range (d-j+1), fun t =>
        term d j k x y z * t^(2*j+k) := by
  ext t
  rw [split_power,Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [split_power,mul_sum,Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [term,mul_pow,pow_add,pow_mul]
  ring

private theorem term_middle (d j : ℕ) (x y z : ℝ) (hj : j ≤ d/2) :
    term d j (d-2*j) x y z =
      (x^(d-2*j) / ((d-2*j).factorial:ℝ)) * ((y*z)^j / (j.factorial:ℝ)^2) := by
  rw [term,show d-j-(d-2*j) = j by omega,← neg_mul_neg y z,mul_pow]
  ring

theorem middle (d : ℕ) (x y z : ℝ) :
    coeff d (fun t : ℝ => (-y*t^2 + (x*t + -z))^d / (d.factorial:ℝ)) =
      Cubic.seriesBlock x y z d := by
  rw [power_expand,map_sum,Cubic.seriesBlock]
  simp only [map_sum,monomial]
  let F (j : ℕ) := ∑ k ∈ range (d-j+1),
    if 2*j+k = d then term d j k x y z else 0
  have hs : range (d/2+1) ⊆ range (d+1) :=
    fun j hj => mem_range.mpr (by have := mem_range.mp hj; omega)
  have h : (∑ j ∈ range (d/2+1), F j) = ∑ j ∈ range (d+1), F j := by
    refine sum_subset hs fun j _ hj => sum_eq_zero fun k _ => if_neg ?_
    simp only [mem_range] at hj
    omega
  refine Eq.trans h.symm (sum_congr rfl fun j hj => ?_)
  have hj' := mem_range_succ_iff.mp hj
  unfold F
  rw [sum_eq_single_of_mem (d-2*j) (mem_range.mpr (by omega)),if_pos (by omega)]
  · exact term_middle d j x y z hj'
  · intro k _ hk
    exact if_neg (by omega)

theorem block (d : ℕ) (x y z : R3) :
    coeff d (fun t : ℝ =>
      ((3/5*R (t • z + (x+y)) - (t^2*R z+(R x+R y)))/4)^d / (d.factorial:ℝ)) =
      Cubic.block z x y d := by
  rw [Cubic.block,← middle]
  congr 1
  ext t
  have h : (3/5*R (t • z + (x+y)) - (t^2*R z+(R x+R y)))/4 =
      -(‖z‖^2/10)*t^2 + (3/10*⟪z,x+y⟫_ℝ*t + -tripleRadial x y) := by
    rw [R,R,R,R,norm_add_sq_real,norm_add_sq_real,real_inner_smul_left,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,tripleRadial]
    ring
  rw [h]

end Extraction
end Strichartz.Free.Gauss.Zonal
