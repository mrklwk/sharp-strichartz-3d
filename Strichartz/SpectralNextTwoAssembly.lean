module

public import Strichartz.SpectralNextTwoExpansion
import all Strichartz.SpectralNextTwoExpansion
public import Strichartz.SpectralNextIdentificationTwoActual
import all Strichartz.SpectralNextIdentificationTwoActual
public import Strichartz.SpectralNextSchur
import all Strichartz.SpectralNextSchur

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Actual planar Gaussian matrix bounds from positive radial covers. -/
noncomputable section
open Finset MvPolynomial Real
open Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
open Strichartz.SpectralNextTwo
open scoped ComplexConjugate
namespace Strichartz.SpectralNextIdentificationTwo

theorem positive_pair_nonneg (n m : Index) : 0≤positivePair n m :=
  mul_nonneg (positive_line_nonneg _ _) (positive_line_nonneg _ _)

theorem positive_pair_symmetry (n m : Index) (h : pairDegree n=pairDegree m) :
    positivePair n m=positivePair m n := by
  have he : conj (entry₂ Polynomial.X n m)=entry₂ Polynomial.X m n := by
    simp only [entry₂,map_mul,matrix_entry_swap]
  rw [pair_equal_degree n m h,pair_equal_degree m n h.symm,Complex.conj_ofReal] at he
  have hr := Complex.ofReal_injective he
  change (3/5:ℝ)*positivePair n m=(3/5)*positivePair m n at hr
  nlinarith only [hr]

def pairForm (S : Finset Index) (c : Index → ℂ) : ℝ :=
  ∑ n ∈ S,∑ m ∈ S,positivePair n m*(conj (c n)*c m).re

def coverWeight (p : Poly) (n : Index) : ℝ :=
  √(factorialWeight (indexFS n))*(p).coeff (indexFS n)

theorem complete_row_of_identification (N : ℕ) (p : Poly) (n : Index)
    (hp : ∀ m ∈ p.support,SpectralNextTwo.degree m=N)
    (hidentify : ∀ m : Index,pairDegree m=N →
      positivePair n m=√(factorialWeight (indexFS n))/√(factorialWeight (indexFS m))*
        ((gaussianBlock (3/5) N (monomial (indexFS m) 1))).coeff (indexFS n)) :
    (∑ m ∈ p.support.map indexEquiv.symm.toEmbedding,positivePair n m*coverWeight p m)=
      √(factorialWeight (indexFS n))*((gaussianBlock (3/5) N p)).coeff (indexFS n) := by
  rw [sum_map,gaussianBlock_coeff_expand,mul_sum]
  apply sum_congr rfl
  intro m hm
  have hd : pairDegree (fromFS m)=N := by
    rw [← degree_indexFS,indexFS_fromFS]
    exact hp m hm
  change positivePair n (fromFS m)*coverWeight p (fromFS m)=_
  rw [hidentify (fromFS m) hd,coverWeight,indexFS_fromFS]
  have hs : √(factorialWeight m)≠0 := (sqrt_pos.mpr (factorialWeight_pos m)).ne'
  field_simp

theorem restricted_row_of_identification (S : Finset Index) (N : ℕ)
    (p : Poly) (hp : ∀ m ∈ p.support,SpectralNextTwo.degree m=N)
    (hpnonneg : ∀ m,0≤(p).coeff m) (hpos : ∀ n ∈ S,0<(p).coeff (indexFS n))
    (B : ℝ) (hbound : ∀ n ∈ S,
      ((gaussianBlock (3/5) N p)).coeff (indexFS n)≤B*(p).coeff (indexFS n))
    (hidentify : ∀ n ∈ S,∀ m : Index,pairDegree m=N →
      positivePair n m=√(factorialWeight (indexFS n))/√(factorialWeight (indexFS m))*
        ((gaussianBlock (3/5) N (monomial (indexFS m) 1))).coeff (indexFS n)) :
    ∀ n ∈ S,(∑ m ∈ S,positivePair n m*coverWeight p m)≤B*coverWeight p n := by
  intro n hn
  have hsub : S ⊆ p.support.map indexEquiv.symm.toEmbedding := by
    intro m hm
    apply mem_map.mpr
    refine ⟨indexFS m,mem_support_iff.mpr (hpos m hm).ne',?_⟩
    exact fromFS_indexFS m
  calc
    _ ≤ ∑ m ∈ p.support.map indexEquiv.symm.toEmbedding,positivePair n m*coverWeight p m := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro m hm hms
      exact mul_nonneg (positive_pair_nonneg n m)
        (mul_nonneg (sqrt_nonneg _) (hpnonneg _))
    _ = √(factorialWeight (indexFS n))*((gaussianBlock (3/5) N p)).coeff (indexFS n) :=
      complete_row_of_identification N p n hp (hidentify n hn)
    _ ≤ B*coverWeight p n := by
      have h := mul_le_mul_of_nonneg_left (hbound n hn) (sqrt_nonneg (factorialWeight (indexFS n)))
      simpa only [coverWeight,mul_left_comm] using h

theorem pairForm_cover_bound (S : Finset Index) (N : ℕ)
    (hN : ∀ n ∈ S,pairDegree n=N) (B : ℝ)
    (hB : ∀ m : Fin 2 →₀ ℕ,degree m=N → ∀ n,
      ((gaussianBlock (3/5) (degree m) (cover m))).coeff n≤B*((cover m)).coeff n)
    (c : Index → ℂ) : pairForm S c≤B*∑ n ∈ S,‖c n‖^2 := by
  classical
  let R := S.image indexFS
  let p := blockCover R
  have hR : ∀ m ∈ R,degree m=N := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    rw [degree_indexFS]
    exact hN n hn
  have hp : ∀ m ∈ p.support,degree m=N := by
    intro m hm
    by_contra h
    exact (mem_support_iff.mp hm) (blockCover_degree_support R N hR m h)
  have hpos : ∀ n ∈ S,0<(p).coeff (indexFS n) := by
    intro n hn
    exact blockCover_pos R _ (mem_image.mpr ⟨n,hn,rfl⟩)
  apply weighted_schur S positivePair (coverWeight p) B
    (fun n _ m _ => positive_pair_nonneg n m)
    (fun n hn m hm => positive_pair_symmetry n m ((hN n hn).trans (hN m hm).symm))
  · intro n hn
    exact mul_pos (sqrt_pos.mpr (factorialWeight_pos _)) (hpos n hn)
  · exact restricted_row_of_identification S N p hp (blockCover_nonneg R) hpos B
      (fun n _ => blockCover_bound R N B hR (fun m hm => hB m (hR m hm)) (indexFS n))
      (fun n hn m hm => positivePair_gaussianBlock n m N (hN n hn) hm)

theorem pairForm_degree_five (S : Finset Index) (N : ℕ)
    (hN : ∀ n ∈ S,pairDegree n=N) (hhigh : 5≤N) (c : Index → ℂ) :
    pairForm S c≤(9/25:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  exact pairForm_cover_bound S N hN (9/25)
    (fun m hm n => cover_coefficient_five m n (by rw [hm]; exact hhigh)) c

theorem pairForm_degree_six (S : Finset Index) (N : ℕ)
    (hN : ∀ n ∈ S,pairDegree n=N) (hhigh : 6≤N) (c : Index → ℂ) :
    pairForm S c≤(161/500:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  exact pairForm_cover_bound S N hN (161/500)
    (fun m hm n => cover_coefficient_six m n (by rw [hm]; exact hhigh)) c

end Strichartz.SpectralNextIdentificationTwo
