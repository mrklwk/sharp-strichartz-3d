module

public import Strichartz.RatGram
import all Strichartz.RatGram

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A rational matrix comparison bounds a complex trilinear form.
The two paired variables are combined before taking the Gram product. -/
open Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.RatTest

variable {X Y : Type} [Fintype X] [Fintype Y]

def imageK (K : Mat X) (F : X → Y → ℚ) (j : X) (z : Y) :=
  ∑ i, F i z * K i j

def contract (K : Mat X) (F : X → Y → ℚ) : Mat Y :=
  fun u v => ∑ i, F i u * imageK K F i v

def diff (r : ℚ) (M N : Mat Y) : Mat Y := fun i j => r*M i j - N i j

noncomputable section

def pairing (K : X → Y → ℚ) (a : X → ℂ) (b : Y → ℂ) :=
  ∑ i, ∑ j, (a i*b j).re * (K i j:ℝ)

def liftVec (F : X → Y → ℚ) (b : Y → ℂ) (i : X) := ∑ j, b j * (F i j:ℂ)

theorem imageK_pair (K : Mat X) (F : X → Y → ℚ) (a : X → ℂ) (b : Y → ℂ) :
    pairing (imageK K F) a b =
      ∑ i, ∑ j, (conj (liftVec F (fun z => conj (b z)) i) * a j).re * (K i j:ℝ) := by
  simp only [pairing,imageK,liftVec,map_sum,map_mul,map_ratCast,starRingEnd_self_apply,
    Rat.cast_sum,Rat.cast_mul,mul_sum,sum_mul,Complex.re_sum]
  conv_rhs =>
    rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem imageK_lift (K : Mat X) (F : X → Y → ℚ) (a b : Y → ℂ) :
    pairing (imageK K F) (liftVec F a) b = pairing (contract K F) a b := by
  simp only [pairing,liftVec,contract,Rat.cast_sum,Rat.cast_mul,mul_sum,sum_mul,Complex.re_sum]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem imageK_energy (K : Mat X) (F : X → Y → ℚ) (b : Y → ℂ) :
    energy K (liftVec F (fun z => conj (b z))) = energy (contract K F) b := by
  rw [show energy K (liftVec F (fun z => conj (b z))) =
    pairing (imageK K F) (liftVec F (fun z => conj (b z))) b from (imageK_pair _ _ _ _).symm,
    imageK_lift]
  rfl

theorem energy_diff (r : ℚ) (M N : Mat Y) (b : Y → ℂ) :
    energy (diff r M N) b = (r:ℝ)*energy M b - energy N b := by
  simp only [energy,diff,Rat.cast_sub,Rat.cast_mul,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem imageK_bound {K : Mat X} {M : Mat Y} {r : ℚ}
    (hK : Positive K) (F : X → Y → ℚ) (h : Positive (diff r M (contract K F)))
    (a : X → ℂ) (b : Y → ℂ) :
    (pairing (imageK K F) a b)^2 ≤ (r:ℝ) * (energy K a * energy M b) := by
  have hd := h.nn b
  rw [energy_diff] at hd
  rw [imageK_pair]
  refine (hK.cs _ _).trans ?_
  rw [imageK_energy,mul_left_comm (r:ℝ),mul_comm (energy K a)]
  exact mul_le_mul_of_nonneg_right (sub_nonneg.mp hd) (hK.nn a)

def tri (T : Cube X) (a b c : X → ℂ) :=
  ∑ x, ∑ y, ∑ z, (a x*b y*c z).re * (T x y z:ℝ)

end

def expandK (A B : Mat X) (F : X × X → X → ℚ) : Cube X :=
  fun x y z => imageK (tensor A B) F (x,y) z

theorem expand_bound (A B C : Mat X) {r : ℚ} (ha : Positive A) (hb : Positive B)
    (F : X × X → X → ℚ) (h : Positive (diff r C (contract (tensor A B) F)))
    (a b c : X → ℂ) :
    (tri (expandK A B F) a b c)^2 ≤ (r:ℝ) * (energy A a * energy B b * energy C c) := by
  have ht := imageK_bound (ha.tensor_pos hb) F h (fun p => a p.1*b p.2) c
  rw [tensor_energy ha hb] at ht
  simp only [pairing,Fintype.sum_prod_type] at ht
  exact ht

end Strichartz.Free.Gauss.RatTest
