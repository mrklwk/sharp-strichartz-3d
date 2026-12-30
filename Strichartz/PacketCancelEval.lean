module

public import Strichartz.PacketCancelDeriv
import all Strichartz.PacketCancelDeriv

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # First and second derivatives of a finite Gaussian overlap

The argument compares two expressions for the derivatives in the same
direction. The first uses the moments of the data, the second differentiates
the finite sum. This avoids a change of coordinates for the tangent space.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.PacketCancel

def wt (z r : R3) := Complex.exp (-(↑‖z-r‖:ℂ)^2/4)
def lin (z r u : R3) := -(↑⟪u,z-r⟫_ℝ:ℂ)/2

theorem shift_wt (q r : R3) : wt q (q+r) = ↑(Real.exp (-‖r‖^2/4)) := by
  rw [wt,show q-(q+r) = -r by abel,norm_neg,Complex.ofReal_exp]
  push_cast
  rfl

theorem shift_lin (q r u : R3) : lin q (q+r) u = ↑⟪u,r⟫_ℝ / 2 := by
  simp [lin,show q-(q+r) = -r by abel]

theorem deriv_wt (z r u : R3) :
    HasDerivAt (fun t : ℝ => wt (z+t • u) r) (wt z r * lin z r u) 0 := by
  have he := deriv_exp_poly (lin z r u) (-(↑‖u‖:ℂ)^2/4)
  refine (he.const_mul (wt z r)).congr_of_eventuallyEq ?_
  filter_upwards with t
  rw [wt,wt,← Complex.exp_add,show z+t • u-r = z-r+t • u by abel,norm_shift,lin]
  congr 1
  ring1

private theorem deriv_affine (x y : ℂ) :
    HasDerivAt (fun t : ℝ => x + ↑t*y) y 0 := by
  have he := ((hasDerivAt_id' (0:ℂ)).mul_const y).const_add x
  simpa using he.comp_ofReal

theorem deriv_lin (z r u : R3) :
    HasDerivAt (fun t : ℝ => lin (z+t • u) r u) (-(↑‖u‖:ℂ)^2/2) 0 := by
  refine (deriv_affine (lin z r u) (-(↑‖u‖:ℂ)^2/2)).congr_of_eventuallyEq ?_
  filter_upwards with t
  rw [lin,lin,show z+t • u-r = z-r+t • u by abel,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  push_cast
  ring1

theorem deriv_inner (z u : R3) :
    HasDerivAt (fun t : ℝ => (↑⟪u,z+t • u⟫_ℝ:ℂ)) ((↑‖u‖:ℂ)^2) 0 := by
  refine (deriv_affine ↑⟪u,z⟫_ℝ ((↑‖u‖:ℂ)^2)).congr_of_eventuallyEq ?_
  filter_upwards with t
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  push_cast
  rfl

variable {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)
  (v : H) (S : Finset R3) (d : R3 → ℂ)

def slope (γ : ℂ) (v : H) (u : R3) :=
  -beta b * (↑⟪u,q⟫_ℝ * moment v (wave ha b p q γ) u 0 +
        ↑a * moment v (wave ha b p q γ) u 1)

def expansion (γ : ℂ) (v : H) (S : Finset R3) (d : R3 → ℂ) : Prop :=
  ∀ (z u : R3), moment v (wave ha b p z γ) u 0 =
    ∑ r ∈ S, conj (d r) * wt z (q+r)

variable (he : expansion ha b p q γ v S d)
include he hγ in
theorem slope_eval (z u : R3) :
    slope ha b p z γ v u =
      ∑ r ∈ S, conj (d r) * wt z (q+r) * lin z (q+r) u := by
  have hm := deriv_moment ha b p z hγ v u 0
  change HasDerivAt _ (slope ha b p z γ v u) _ at hm
  unfold expansion at he
  simp_rw [he] at hm
  apply hm.unique
  apply HasDerivAt.fun_sum
  intro r _
  rw [mul_assoc]
  exact (deriv_wt z (q+r) u).const_mul _

include he hγ in
theorem slope_deriv_eval (u : R3) :
    HasDerivAt (fun t : ℝ => slope ha b p (q+t • u) γ v u)
      (∑ r ∈ S, conj (d r) * wt q (q+r) * ((↑⟪u,r⟫_ℝ:ℂ)^2/4 - (↑‖u‖:ℂ)^2/2)) 0 := by
  simp_rw [slope_eval ha b p q hγ v S d he]
  apply HasDerivAt.fun_sum
  intro r _
  have hd := ((deriv_wt q (q+r) u).const_mul (conj (d r))).mul (deriv_lin q (q+r) u)
  convert hd using 1
  rw [zero_smul,add_zero,shift_lin]
  ring1

include hγ in
theorem slope_deriv (u : R3)
    (hz : moment v (wave ha b p q γ) u 0 = 0)
    (hl : moment v (wave ha b p q γ) u 1 = 0) :
    HasDerivAt (fun t : ℝ => slope ha b p (q+t • u) γ v u)
      ((beta b * ↑a)^2 * moment v (wave ha b p q γ) u 2) 0 := by
  have h0 := deriv_moment ha b p q hγ v u 0
  have h1 := deriv_moment ha b p q hγ v u 1
  have hd := (((deriv_inner q u).mul h0).add (h1.const_mul (↑a:ℂ))).const_mul (-beta b)
  unfold slope
  convert hd using 1
  simp only [zero_smul,add_zero,hz,hl,Nat.reduceAdd]
  ring1

end Strichartz.Free.Gauss.PacketCancel
