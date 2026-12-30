module

public import Strichartz.SpectralNextTwoRadial
import all Strichartz.SpectralNextTwoRadial
public import Strichartz.BinomialCorrelation
import all Strichartz.BinomialCorrelation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The planar radial eigenvalue equals the exact binomial diagonal. -/
noncomputable section
open Finset MvPolynomial
namespace Strichartz.SpectralNextTwo

def radialValue (q : ℝ) (a j : ℕ) : ℝ :=
  q^j*∑ i∈range (a+1),(a.choose i:ℝ)*((a+j).choose i:ℝ)*q^(2*a-2*i)*(1-q)^(2*i)

theorem blockCoeff_lowering (q : ℝ) (a j k : ℕ) (hk : k≤a) :
    blockCoeff q (2*a+j) k *
        ((4:ℝ)^k*(a.descFactorial k:ℝ)*((a+j).descFactorial k:ℝ)) =
      q^j*(a.choose k:ℝ)*((a+j).choose k:ℝ)*q^(2*a-2*k)*(1-q)^(2*k) := by
  have hf : (k.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp : (4:ℝ)^k≠0 := pow_ne_zero _ (by norm_num)
  have he : 2*a+j-2*k=j+(2*a-2*k) := by omega
  rw [blockCoeff,Strichartz.SpectralNextRadial.blockCoeff,he,pow_add,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem radial_block_term (q : ℝ) (a k : ℕ) (e : Fin 2 →₀ ℕ)
    (he : ∀ i,e i≤1) (hk : k≤a) :
    C (blockCoeff q (2*a+degree e) k)*radius^k*laplacian^[k] (radial a e) =
      C (q^(degree e)*(a.choose k:ℝ)*((a+degree e).choose k:ℝ)*
        q^(2*a-2*k)*(1-q)^(2*k))*radial a e := by
  rw [iterated_radial a k e he hk,← blockCoeff_lowering q a (degree e) k hk]
  simp only [map_mul]
  have hp : radius^k*radial (a-k) e=radial a e := by
    unfold radial
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hk]
  rw [← hp]
  ring

theorem gaussianBlock_radial (q : ℝ) (a : ℕ) (e : Fin 2 →₀ ℕ) (he : ∀ i,e i≤1) :
    gaussianBlock q (2*a+degree e) (radial a e)=
      C (radialValue q a (degree e))*radial a e := by
  unfold gaussianBlock
  have hh : a+1≤(2*a+degree e)/2+1 := by omega
  rw [← sum_subset (s₁:=range (a+1)) (s₂:=range ((2*a+degree e)/2+1))
    (f:=fun k => C (blockCoeff q (2*a+degree e) k)*radius^k*laplacian^[k] (radial a e))
    (range_mono hh) (by
      intro k hk hn
      have hl : a<k := by simp only [mem_range] at hn; omega
      rw [iterated_radial_excess a k e he hl,mul_zero])]
  unfold radialValue
  rw [Finset.mul_sum,map_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro k hk
  have hk' : k≤a := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [radial_block_term q a k e he hk']
  congr 2
  ring

theorem radialValue_diagonal (q : ℝ) (a j : ℕ) :
    radialValue q a j=BinomialEnergy.diagonal q a j := by
  let f := fun i:ℕ => (a.choose i:ℝ)*((a+j).choose (i+j):ℝ)*
    q^(2*i+j)*(1-q)^(2*a-2*i)
  have hr := sum_range_reflect f (a+1)
  rw [Nat.add_sub_cancel] at hr
  have hd : BinomialEnergy.diagonal q a j=∑ i∈range (a+1),f i := by
    unfold BinomialEnergy.diagonal f
    congr 1
  rw [hd,←hr]
  unfold radialValue
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hia : i≤a := Nat.le_of_lt_succ (mem_range.mp hi)
  have hchoose : (a+j).choose ((a-i)+j)=(a+j).choose i := by
    rw [show a-i+j=(a+j)-i by omega,Nat.choose_symm (by omega)]
  unfold f
  rw [Nat.choose_symm hia,hchoose,
    show 2*a-2*(a-i)=2*i by omega,
    show 2*(a-i)+j=j+(2*a-2*i) by omega,pow_add]
  ring

theorem radialValue_five {a j : ℕ} (h : 5≤2*a+j) : radialValue (3/5) a j≤9/25 := by
  rw [radialValue_diagonal]
  exact BinomialEnergy.diagonal_degree_five h

theorem radialValue_six {a j : ℕ} (h : 6≤2*a+j) : radialValue (3/5) a j≤161/500 := by
  rw [radialValue_diagonal]
  exact BinomialEnergy.diagonal_degree_six h

end Strichartz.SpectralNextTwo
