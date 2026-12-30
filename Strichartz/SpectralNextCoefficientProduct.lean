module

public import Strichartz.SpectralNextIdentificationIndex
import all Strichartz.SpectralNextIdentificationIndex

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Cartesian expansion of the positive Gaussian coefficient into a single
finite sum over the four contraction counts. -/
noncomputable section
open Finset MvPolynomial Real
open Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
namespace Strichartz.SpectralNextIdentification

def contractionBox (n : Fin 4 →₀ ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset (fun i => range (n i+1))

def contractionTerm (q b : ℝ) (n m : Fin 4 →₀ ℕ) (r : Fin 4 → ℕ) : ℝ :=
  ∏ i : Fin 4,if r i≤m i then
    q^(r i)/((r i).factorial:ℝ)*realQuadratic b (n i-r i)*realQuadratic b (m i-r i)
    else 0

def contractionSum (q b : ℝ) (n m : Fin 4 →₀ ℕ) : ℝ :=
  ∑ r ∈ contractionBox n,contractionTerm q b n m r

theorem contraction_sum_product (q b : ℝ) (n m : Fin 4 →₀ ℕ) :
    contractionSum q b n m=∏ i : Fin 4,positiveCoefficient q b (n i) (m i) := by
  unfold contractionSum contractionBox contractionTerm positiveCoefficient
  exact (prod_univ_sum (fun i : Fin 4 => range (n i+1))
    (fun i r => if r≤m i then
      q^r/(r.factorial:ℝ)*realQuadratic b (n i-r)*realQuadratic b (m i-r) else 0)).symm

theorem sqrt_factorialWeight (n : Fin 4 →₀ ℕ) :
    √(factorialWeight n)=∏ i : Fin 4,√((n i).factorial:ℝ) := by
  exact sqrt_prod _ (fun i _ => Nat.cast_nonneg _)

theorem positive_four_product (n m : Index) :
    positiveFour n m=
      √(factorialWeight (indexFS n))*√(factorialWeight (indexFS m))*
        ∏ i : Fin 4,positiveCoefficient (3/5) (1/5) (indexFS n i) (indexFS m i) := by
  simp only [sqrt_factorialWeight,indexFS_apply,coordinates,Fin.prod_univ_succ,
    Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.prod_univ_zero,mul_one,positiveFour,positiveLine]
  ring

theorem positive_four_contractions (n m : Index) :
    positiveFour n m=
      √(factorialWeight (indexFS n))*√(factorialWeight (indexFS m))*
        contractionSum (3/5) (1/5) (indexFS n) (indexFS m) := by
  rw [contraction_sum_product,positive_four_product]

theorem mem_contractionBox (n : Fin 4 →₀ ℕ) (r : Fin 4 → ℕ) :
    r ∈ contractionBox n ↔ ∀ i,r i≤n i := by
  simp only [contractionBox,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]

theorem contraction_term_nonneg {q b : ℝ} (hq : 0≤q) (hb : 0≤b)
    (n m : Fin 4 →₀ ℕ) (r : Fin 4 → ℕ) : 0≤contractionTerm q b n m r := by
  unfold contractionTerm
  apply prod_nonneg
  intro i hi
  split_ifs
  · apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · unfold realQuadratic; split_ifs <;> positivity
    · unfold realQuadratic; split_ifs <;> positivity
  · exact le_rfl

theorem contraction_term_zero_of_excess (q b : ℝ) (n m : Fin 4 →₀ ℕ)
    (r : Fin 4 → ℕ) (i : Fin 4) (hi : m i<r i) : contractionTerm q b n m r=0 := by
  unfold contractionTerm
  exact prod_eq_zero (mem_univ i) (by rw [if_neg (by omega)])

theorem contraction_term_zero_of_left_odd (q b : ℝ) (n m : Fin 4 →₀ ℕ)
    (r : Fin 4 → ℕ) (i : Fin 4) (hi : (n i-r i)%2≠0) :
    contractionTerm q b n m r=0 := by
  unfold contractionTerm
  apply prod_eq_zero (mem_univ i)
  split_ifs <;> simp [realQuadratic,hi]

theorem contraction_term_zero_of_right_odd (q b : ℝ) (n m : Fin 4 →₀ ℕ)
    (r : Fin 4 → ℕ) (i : Fin 4) (hi : (m i-r i)%2≠0) :
    contractionTerm q b n m r=0 := by
  unfold contractionTerm
  apply prod_eq_zero (mem_univ i)
  split_ifs <;> simp [realQuadratic,hi]

end Strichartz.SpectralNextIdentification
