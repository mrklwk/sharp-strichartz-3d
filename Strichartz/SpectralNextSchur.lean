module

public import Strichartz.SpectralNextSigns
import all Strichartz.SpectralNextSigns
public import Strichartz.SpectralNextFinite
import all Strichartz.SpectralNextFinite

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Weighted Schur comparison for the actual fixed-degree Gaussian matrix. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext

theorem matrix_entry_swap (P : ℝ[X]) (m n : ℕ) :
    conj (polynomialMatrix P m n)=polynomialMatrix P n m := by
  rw [← polynomial_act_entry,← polynomial_act_entry]
  exact polynomial_pair_swap P (standard m) (standard n)

theorem tensor_entry_swap (P : ℝ[X]) (m n : Index) : conj (entry P m n)=entry P n m := by
  simp only [entry,entry₂,map_mul,matrix_entry_swap]

theorem positive_four_symmetry (m n : Index) (h : degree m=degree n) :
    positiveFour m n=positiveFour n m := by
  have he := tensor_entry_swap X m n
  rw [equal_degree_entry m n h,equal_degree_entry n m h.symm,Complex.conj_ofReal] at he
  have hr := Complex.ofReal_injective he
  nlinarith only [hr]

theorem weighted_schur {ι : Type*} (S : Finset ι) (A : ι → ι → ℝ)
    (w : ι → ℝ) (B : ℝ)
    (hA : ∀ i ∈ S,∀ j ∈ S,0≤A i j)
    (hS : ∀ i ∈ S,∀ j ∈ S,A i j=A j i)
    (hw : ∀ i ∈ S,0<w i)
    (hrow : ∀ i ∈ S,(∑ j ∈ S,A i j*w j)≤B*w i) (c : ι → ℂ) :
    (∑ i ∈ S,∑ j ∈ S,A i j*(conj (c i)*c j).re)≤B*∑ i ∈ S,‖c i‖^2 := by
  let R : ι → ι → ℝ := fun i j => A i j*w j*(‖c i‖^2/w i)
  have point (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      2*(A i j*(conj (c i)*c j).re)≤R i j+R j i := by
    have hn : (conj (c i)*c j).re≤‖c i‖*‖c j‖ := by
      simpa only [norm_mul,Complex.norm_conj] using Complex.re_le_norm (conj (c i)*c j)
    have hs : 2*(‖c i‖*‖c j‖)≤w j*(‖c i‖^2/w i)+w i*(‖c j‖^2/w j) := by
      have hwi := hw i hi
      have hwj := hw j hj
      field_simp
      nlinarith only [sq_nonneg (‖c i‖*w j-‖c j‖*w i)]
    have h₁ := mul_le_mul_of_nonneg_left hn (hA i hi j hj)
    have h₂ := mul_le_mul_of_nonneg_left hs (hA i hi j hj)
    dsimp only [R]
    rw [hS j hj i hi]
    nlinarith only [h₁,h₂]
  have total (i : ι) (hi : i ∈ S) : (∑ j ∈ S,R i j)≤B*‖c i‖^2 := by
    dsimp only [R]
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (hrow i hi)
      (div_nonneg (sq_nonneg _) (hw i hi).le)).trans_eq ?_
    field_simp [(hw i hi).ne']
  have hp : 2*(∑ i ∈ S,∑ j ∈ S,A i j*(conj (c i)*c j).re)≤
      ∑ i ∈ S,∑ j ∈ S,(R i j+R j i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_sum]
    exact sum_le_sum fun j hj => point i hi j hj
  simp only [sum_add_distrib] at hp
  rw [sum_comm (f:=fun i j => R j i)] at hp
  have ht := sum_le_sum (s:=S) fun i hi => total i hi
  rw [← mul_sum] at ht
  linarith only [hp,ht]

def blockForm (S : Finset Index) (c : Index → ℂ) : ℝ :=
  ∑ i ∈ S,∑ j ∈ S,positiveFour i j*(conj (c i)*c j).re

theorem actual_block_schur (S : Finset Index) (N : ℕ)
    (hN : ∀ i ∈ S,degree i=N) (w : Index → ℝ) (B : ℝ)
    (hw : ∀ i ∈ S,0<w i)
    (hrow : ∀ i ∈ S,(∑ j ∈ S,positiveFour i j*w j)≤B*w i) (c : Index → ℂ) :
    blockForm S c≤B*∑ i ∈ S,‖c i‖^2 := by
  exact weighted_schur S positiveFour w B (fun i _ j _ => positive_four_nonneg i j)
    (fun i hi j hj => positive_four_symmetry i j ((hN i hi).trans (hN j hj).symm)) hw hrow c

end Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
