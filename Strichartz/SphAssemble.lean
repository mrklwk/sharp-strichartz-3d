module

public import Strichartz.SphPair
import all Strichartz.SphPair
public import Strichartz.SphExtract
import all Strichartz.SphExtract
public import Strichartz.SphLevels
import all Strichartz.SphLevels

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Expansion of the cubic polynomial test in spherical modes

The same radial and angular expectations give the finite block
formula and the permutations of the three arguments. In the test
itself the last argument receives the conjugated coefficients. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal
open Cost

theorem value3_cycle (μ : SphereMean) (S : Finset R3) (u v z : R3 → ℂ) (a b c : Index) :
    value3 μ S u v z a b c = value3 μ S v z u b c a := by
  unfold value3
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun r _ => ?_
  rw [← expect_modes μ radialMean,← expect_modes μ radialMean,
    mul_assoc,mul_comm (u x),mul_assoc (shellMode a x),mul_comm (shellMode a x)]

theorem value3_swap (μ : SphereMean) (S : Finset R3) (u v z : R3 → ℂ) (a b c : Index) :
    value3 μ S u v z a b c = value3 μ S v u z b a c := by
  unfold value3
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [← expect_modes μ radialMean,← expect_modes μ radialMean,
    mul_comm (u x),mul_comm (shellMode a x)]

private def combine (S : Finset R3) (z : R3 → ℂ) : (R3 → R3 → R3 → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ r ∈ S, ∑ x ∈ S, ∑ y ∈ S, (z x * z y * conj (z r)).re * f x y r
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum,mul_left_comm]

theorem block_levels (μ : SphereMean) (d : ℕ) :
    (fun x y r => Cubic.block r x y d) =
      ∑ i ∈ range (d+1), ∑ a ∈ level i, ∑ b ∈ level (d-i), ∑ c ∈ level d,
        sphAtom μ a b c := by
  ext x y r
  rw [packet_block μ radialMean,packet_add,sum_mul,map_sum]
  simp only [expect_packet_three,Finset.sum_apply]

theorem cubic_levels (μ : SphereMean) (S : Finset R3) (z : R3 → ℂ) (N : ℕ) :
    PolynomialTest.cubic S z N =
      ∑ d ∈ range (N+1), ∑ i ∈ range (d+1),
        ∑ a ∈ level i, ∑ b ∈ level (d-i), ∑ c ∈ level d,
          value3 μ S z z (fun r => conj (z r)) a b c := by
  unfold PolynomialTest.cubic
  refine sum_congr rfl fun d _ => ?_
  calc
    _ = combine S z (fun x y r => Cubic.block r x y d) := by
      simp only [combine,LinearMap.coe_mk,AddHom.coe_mk,Cubic.row,mul_sum,Complex.re_sum]
      refine sum_congr rfl fun r _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [← mul_assoc,mul_comm (conj (z r)),Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero]
    _ = _ := by
      rw [block_levels μ d]
      simp only [map_sum]
      rfl

end Strichartz.Free.Gauss.Zonal
