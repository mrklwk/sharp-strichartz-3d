module

public import Strichartz.SpectralNextAssembly
import all Strichartz.SpectralNextAssembly

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Orthogonal time splitting into total-degree Gaussian blocks. -/
noncomputable section
open MeasureTheory Finset Real Polynomial
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext

theorem normalized_moment_all (S : Finset Index) (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    normalizedMoment S c a=
      ∑ i ∈ S,∑ j ∈ S,if degree i=degree j then positiveFour i j*(conj (c i)*c j).re else 0 := by
  have ht := congrArg Complex.re (finite_time_blocks X S S c c ha)
  rw [← finite_square_time_integral,Complex.ofReal_re] at ht
  rw [normalizedMoment,ht]
  simp only [Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases he : degree i=degree j
  · rw [if_pos he,if_pos he,equal_degree_entry i j he]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  · simp [he]

theorem normalized_moment_degree_blocks (S : Finset Index) (c : Index → ℂ)
    {a : ℂ} (ha : 0<a.re) :
    normalizedMoment S c a=
      ∑ N ∈ S.image degree,normalizedMoment (S.filter (fun i => degree i=N)) c a := by
  rw [normalized_moment_all S c ha]
  have hmap : ∀ i ∈ S,degree i ∈ S.image degree := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro N hN
  rw [normalized_moment_block _ N (fun i hi => (mem_filter.mp hi).2) c ha,blockForm]
  apply sum_congr rfl
  intro i hi
  rw [sum_filter]
  apply sum_congr rfl
  intro j hj
  have he := (mem_filter.mp hi).2
  rw [he]
  simp only [eq_comm]

theorem normalized_moment_of_degree_bounds (S : Finset Index) (c : Index → ℂ)
    {a : ℂ} (ha : 0<a.re) (B : ℝ)
    (hb : ∀ N ∈ S.image degree,
      normalizedMoment (S.filter (fun i => degree i=N)) c a≤
        B*∑ i ∈ S.filter (fun i => degree i=N),‖c i‖^2) :
    normalizedMoment S c a≤B*∑ i ∈ S,‖c i‖^2 := by
  rw [normalized_moment_degree_blocks S c ha]
  calc
    _ ≤ ∑ N ∈ S.image degree,B*∑ i ∈ S.filter (fun i => degree i=N),‖c i‖^2 :=
      sum_le_sum hb
    _ = _ := by
      rw [← mul_sum,sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem degree hi)]

end Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
