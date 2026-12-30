module

public import Strichartz.ZonalCauchy
import all Strichartz.ZonalCauchy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The cubic bound in the original packet coordinates.
The remaining scalar condition is a finite sum of rational numbers
at any given degree and angular index. -/
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal
open Tensor Cubic PolynomialTest

variable (S : Finset R3) (z : R3 → ℂ)

theorem output_mass (d : ℕ) : bracket S z S z (P d) = degreeMass S z d := by
  simp only [bracket,LinearMap.coe_mk,AddHom.coe_mk,P,Pi.smul_apply,smul_eq_mul,degreeMass,
    G,M,pow_zero,mul_one,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,real_inner_comm y x]
  ring

theorem complex_mass (d : ℕ) :
    (∑ x ∈ S, ∑ y ∈ S, conj (z x)*z y*(P d x y:ℂ)) = ↑(degreeMass S z d) := by
  rw [← output_mass]
  apply Complex.ext
  · simp [bracket,Complex.re_sum]
  · rw [Complex.ofReal_im]
    set f := fun x y => conj (z x)*z y*(P d x y:ℂ)
    have he : (∑ x ∈ S, ∑ y ∈ S, f x y) = conj (∑ x ∈ S, ∑ y ∈ S, f x y) := by
      simp only [map_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [f,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,P_comm d y x]
      ring
    have h := congrArg Complex.im he
    rw [Complex.conj_im] at h
    linarith only [h]

def pairCoef (p : Pair) := z p.1*z p.2
def convolution (d : ℕ) :=
  ∑ i ∈ range (d+1), degreeMass S z i * degreeMass S z (d-i)
def rowValue (d : ℕ) := ∑ r ∈ S, (conj (z r)*row S z r d).re

theorem pair_product (i j : ℕ) :
    bracket (S ×ˢ S) (pairCoef z) (S ×ˢ S) (pairCoef z)
      (fun p q => P i p.1 q.1 * P j p.2 q.2) =
    degreeMass S z i * degreeMass S z j := by
  have h := congrArg Complex.re (congrArg₂ (· * ·) (complex_mass S z i) (complex_mass S z j))
  rw [← Complex.ofReal_mul,Complex.ofReal_re] at h
  refine Eq.trans ?_ h
  simp only [bracket,LinearMap.coe_mk,AddHom.coe_mk,sum_product,pairCoef,sum_mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [map_mul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem pair_mass (d : ℕ) :
    bracket (S ×ˢ S) (pairCoef z) (S ×ˢ S) (pairCoef z) (pairK d) = convolution S z d := by
  have h : pairK d = ∑ i ∈ range (d+1), fun p q : Pair =>
      P i p.1 q.1 * P (d-i) p.2 q.2 := by
    ext p q
    simp [pairK,Finset.sum_apply]
  rw [h,map_sum]
  exact sum_congr rfl fun i _ => pair_product S z i (d-i)

theorem row_eq (d : ℕ) :
    bracket S z (S ×ˢ S) (pairCoef z) (fun r p => block r p.1 p.2 d) = rowValue S z d := by
  simp only [bracket,LinearMap.coe_mk,AddHom.coe_mk,sum_product,pairCoef,rowValue,row,
    mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_
  rw [← mul_assoc _ _ (↑(block x y u d):ℂ),Complex.mul_re _ (↑(block _ _ _ _)),Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

theorem row_bound (d : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ n ≤ d/2, rateSum d n ≤ C) :
    rowValue S z d ^ 2 ≤ C * degreeMass S z d * convolution S z d := by
  rw [← row_eq,← output_mass,← pair_mass]
  exact degree_bound _ _ _ _ d C hc h

theorem tail_row (d : ℕ) (_hd : 28 ≤ d)
    (h : ∀ n ≤ d/2, rateSum d n ≤ 47/50) :
    rowValue S z d ^ 2 ≤ 47/50 * degreeMass S z d * convolution S z d :=
  row_bound S z d _ (by norm_num) h

end Strichartz.Free.Gauss.Zonal
