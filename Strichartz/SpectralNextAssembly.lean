module

public import Strichartz.SpectralNextNormalization
import all Strichartz.SpectralNextNormalization
public import Strichartz.SpectralNextPhysical
import all Strichartz.SpectralNextPhysical

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Positive-cover Schur assembly, with coefficient identification made
an explicit hypothesis until the finite coefficient reindexing is supplied. -/
noncomputable section
open Finset MvPolynomial Real
open Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
open Strichartz.SpectralNextRadial
namespace Strichartz.SpectralNextIdentification

def coverWeight (p : Poly) (n : Index) : ℝ :=
  √(factorialWeight (indexFS n))*(p).coeff (indexFS n)

theorem complete_row_of_identification (N : ℕ) (p : Poly) (n : Index)
    (hp : ∀ m ∈ p.support,SpectralNextRadial.degree m=N)
    (hidentify : ∀ m : Index,Free.Gauss.Line.Fock.Basis.SpectralNext.degree m=N →
      positiveFour n m=√(factorialWeight (indexFS n))/√(factorialWeight (indexFS m))*
        ((gaussianBlock (3/5) N (monomial (indexFS m) 1))).coeff (indexFS n)) :
    (∑ m ∈ p.support.map indexEquiv.symm.toEmbedding,positiveFour n m*coverWeight p m)=
      √(factorialWeight (indexFS n))*((gaussianBlock (3/5) N p)).coeff (indexFS n) := by
  rw [sum_map,gaussianBlock_coeff_expand,mul_sum]
  apply sum_congr rfl
  intro m hm
  have hd : Free.Gauss.Line.Fock.Basis.SpectralNext.degree (fromFS m)=N := by
    rw [← degree_indexFS,indexFS_fromFS]
    exact hp m hm
  change positiveFour n (fromFS m)*coverWeight p (fromFS m)=_
  rw [hidentify (fromFS m) hd,coverWeight,indexFS_fromFS]
  have hs : √(factorialWeight m)≠0 := (sqrt_pos.mpr (factorialWeight_pos m)).ne'
  field_simp

theorem restricted_row_of_identification (S : Finset Index) (N : ℕ)
    (p : Poly) (hp : ∀ m ∈ p.support,SpectralNextRadial.degree m=N)
    (hpnonneg : ∀ m,0≤(p).coeff m) (hpos : ∀ n ∈ S,0<(p).coeff (indexFS n))
    (B : ℝ) (hbound : ∀ n ∈ S,
      ((gaussianBlock (3/5) N p)).coeff (indexFS n)≤B*(p).coeff (indexFS n))
    (hidentify : ∀ n ∈ S,∀ m : Index,Free.Gauss.Line.Fock.Basis.SpectralNext.degree m=N →
      positiveFour n m=√(factorialWeight (indexFS n))/√(factorialWeight (indexFS m))*
        ((gaussianBlock (3/5) N (monomial (indexFS m) 1))).coeff (indexFS n)) :
    ∀ n ∈ S,(∑ m ∈ S,positiveFour n m*coverWeight p m)≤B*coverWeight p n := by
  intro n hn
  have hsub : S ⊆ p.support.map indexEquiv.symm.toEmbedding := by
    intro m hm
    apply mem_map.mpr
    refine ⟨indexFS m,mem_support_iff.mpr (hpos m hm).ne',?_⟩
    exact fromFS_indexFS m
  calc
    _ ≤ ∑ m ∈ p.support.map indexEquiv.symm.toEmbedding,positiveFour n m*coverWeight p m := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro m hm hms
      exact mul_nonneg (positive_four_nonneg n m)
        (mul_nonneg (sqrt_nonneg _) (hpnonneg _))
    _ = √(factorialWeight (indexFS n))*((gaussianBlock (3/5) N p)).coeff (indexFS n) :=
      complete_row_of_identification N p n hp (hidentify n hn)
    _ ≤ B*coverWeight p n := by
      have h := mul_le_mul_of_nonneg_left (hbound n hn) (sqrt_nonneg (factorialWeight (indexFS n)))
      simpa only [coverWeight,mul_left_comm] using h

theorem normalized_moment_high_of_identification (S : Finset Index) (N : ℕ)
    (hN : ∀ n ∈ S,Free.Gauss.Line.Fock.Basis.SpectralNext.degree n=N) (hhigh : 21≤N)
    (hidentify : ∀ n ∈ S,∀ m : Index,Free.Gauss.Line.Fock.Basis.SpectralNext.degree m=N →
      positiveFour n m=√(factorialWeight (indexFS n))/√(factorialWeight (indexFS m))*
        ((gaussianBlock (3/5) N (monomial (indexFS m) 1))).coeff (indexFS n))
    (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    normalizedMoment S c a≤(3/10:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  classical
  let R := S.image indexFS
  let p := blockCover R
  have hR : ∀ m ∈ R,SpectralNextRadial.degree m=N := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    rw [degree_indexFS]
    exact hN n hn
  have hp : ∀ m ∈ p.support,SpectralNextRadial.degree m=N := by
    intro m hm
    by_contra h
    exact (mem_support_iff.mp hm) (blockCover_degree_support R N hR m h)
  have hpos : ∀ n ∈ S,0<(p).coeff (indexFS n) := by
    intro n hn
    exact blockCover_pos R _ (mem_image.mpr ⟨n,hn,rfl⟩)
  apply normalized_moment_schur S N hN (coverWeight p) (3/10)
  · intro n hn
    exact mul_pos (sqrt_pos.mpr (factorialWeight_pos _)) (hpos n hn)
  · exact restricted_row_of_identification S N p hp (blockCover_nonneg R) hpos
      (3/10) (fun n _ => blockCover_high R N hR hhigh (indexFS n)) hidentify
  · exact ha

end Strichartz.SpectralNextIdentification
