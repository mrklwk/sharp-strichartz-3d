module

public import Strichartz.SpectralNextRadial
import all Strichartz.SpectralNextRadial
public import Strichartz.WeightedNextTail
import all Strichartz.WeightedNextTail

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The explicit positive-parity candidate is an exact eigenvector of
the finite radial Laplacian operator. This is the algebraic eigenvector
identity; identifying this operator with the actual Cartesian Gram
matrix remains a separate Gaussian generating-function calculation. -/
noncomputable section
open Finset MvPolynomial
namespace Strichartz.SpectralNextRadial

def blockCoeff (q : ℝ) (N k : ℕ) : ℝ :=
  q^(N-2*k)*(1-q)^(2*k)/((4:ℝ)^k*(k.factorial:ℝ)^2)

def gaussianBlock (q : ℝ) (N : ℕ) (p : Poly) : Poly :=
  ∑ k ∈ range (N/2+1),C (blockCoeff q N k)*radius^k*laplacian^[k] p

theorem blockCoeff_lowering (q : ℝ) (a j k : ℕ) (hk : k≤a) :
    blockCoeff q (2*a+j) k *
        ((4:ℝ)^k*(a.descFactorial k:ℝ)*((a+j+1).descFactorial k:ℝ)) =
      q^j*(a.choose k:ℝ)*((a+j+1).choose k:ℝ)*q^(2*a-2*k)*(1-q)^(2*k) := by
  have hf : (k.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp : (4:ℝ)^k≠0 := pow_ne_zero _ (by norm_num)
  have he : 2*a+j-2*k=j+(2*a-2*k) := by omega
  rw [blockCoeff,he,pow_add,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem radial_block_term (q : ℝ) (a k : ℕ) (e : Fin 4 →₀ ℕ)
    (he : ∀ i,e i≤1) (hk : k≤a) :
    C (blockCoeff q (2*a+degree e) k)*radius^k*laplacian^[k] (radial a e) =
      C (q^(degree e)*(a.choose k:ℝ)*((a+degree e+1).choose k:ℝ)*
        q^(2*a-2*k)*(1-q)^(2*k))*radial a e := by
  rw [iterated_radial a k e he hk,← blockCoeff_lowering q a (degree e) k hk]
  simp only [map_mul]
  have hp : radius^k*radial (a-k) e=radial a e := by
    unfold radial
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hk]
  rw [← hp]
  ring

theorem gaussianBlock_radial (q : ℝ) (a : ℕ) (e : Fin 4 →₀ ℕ) (he : ∀ i,e i≤1) :
    gaussianBlock q (2*a+degree e) (radial a e)=
      C (BinomialEnergy.fourEigenvalue q a (degree e))*radial a e := by
  unfold gaussianBlock
  have hh : a+1≤(2*a+degree e)/2+1 := by omega
  rw [← sum_subset (s₁:=range (a+1)) (s₂:=range ((2*a+degree e)/2+1))
    (f:=fun k => C (blockCoeff q (2*a+degree e) k)*radius^k*laplacian^[k] (radial a e))
    (range_mono hh) (by
      intro k hk hn
      have hl : a<k := by simp only [mem_range] at hn; omega
      rw [iterated_radial_excess a k e he hl,mul_zero])]
  unfold BinomialEnergy.fourEigenvalue
  rw [Finset.mul_sum,map_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro k hk
  have hk' : k≤a := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [radial_block_term q a k e he hk']
  congr 2
  ring

theorem gaussianBlock_high_radial (a : ℕ) (e : Fin 4 →₀ ℕ)
    (he : ∀ i,e i≤1) (hN : 21≤2*a+degree e) :
    ∃ bound : ℝ, bound<3/10 ∧ gaussianBlock (3/5) (2*a+degree e) (radial a e)=C bound*radial a e :=
  ⟨BinomialEnergy.fourEigenvalue (3/5) a (degree e),
    BinomialEnergy.fourEigenvalue_tail hN,gaussianBlock_radial (3/5) a e he⟩

end Strichartz.SpectralNextRadial
