module

public import Strichartz.SpectralNextTwoHigh
import all Strichartz.SpectralNextTwoHigh

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual finite planar mean estimate, including the exceptional
axis-supported cubic and quartic blocks and the even-degree gap. -/
noncomputable section
open MeasureTheory Finset Real
open Strichartz.Free.Gauss
open Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
open scoped ComplexConjugate
namespace Strichartz.SpectralNextIdentificationTwo

theorem pairForm_axis_bound (S : Finset Index) (N : ℕ) (B : ℝ)
    (hN : ∀ n ∈ S,pairDegree n=N)
    (hs : S ⊆ {(N,0),(0,N)})
    (hr : ∀ n ∈ ({(N,0),(0,N)} : Finset Index),
      (∑ m ∈ ({(N,0),(0,N)} : Finset Index),positivePair n m)≤B)
    (c : Index → ℂ) : pairForm S c≤B*∑ n ∈ S,‖c n‖^2 := by
  apply weighted_schur S positivePair (fun _ => 1) B
    (fun n _ m _ => positive_pair_nonneg n m)
    (fun n hn m hm => positive_pair_symmetry n m ((hN n hn).trans (hN m hm).symm))
    (fun _ _ => by norm_num)
  intro n hn
  simp only [mul_one]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => positive_pair_nonneg n m)).trans
    (hr n (hs hn))

theorem pairForm_axis_three (S : Finset Index) (hN : ∀ n ∈ S,pairDegree n=3)
    (hs : S ⊆ {(3,0),(0,3)}) (c : Index → ℂ) :
    pairForm S c≤(9/25:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  apply pairForm_axis_bound S 3 (9/25) hN hs
  intro n hn
  simp only [mem_insert,mem_singleton] at hn
  rcases hn with rfl|rfl <;>
    norm_num [positivePair,positiveLine_zero,positiveLine_three,
      positiveLine_odd_zero.1,positiveLine_odd_zero.2]

theorem pairForm_axis_four (S : Finset Index) (hN : ∀ n ∈ S,pairDegree n=4)
    (hs : S ⊆ {(4,0),(0,4)}) (c : Index → ℂ) :
    pairForm S c≤(161/500:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  apply pairForm_axis_bound S 4 (161/500) hN hs
  intro n hn
  simp only [mem_insert,mem_singleton] at hn
  rcases hn with rfl|rfl <;>
    norm_num [positivePair,positiveLine_zero,positiveLine_four,positiveLine_four_cross,
      mul_comm (positiveLine 0 4) (positiveLine 4 0)]

def meanWeight (N : ℕ) : ℝ := if N%2=0 then 161/500 else 9/25

theorem pairForm_supported_block (S : Finset Index) (N : ℕ)
    (hN : ∀ n ∈ S,pairDegree n=N) (hhigh : 3≤N)
    (haxis : ∀ n ∈ S,N≤4 → n.1=0 ∨ n.2=0) (c : Index → ℂ) :
    pairForm S c≤meanWeight N*∑ n ∈ S,‖c n‖^2 := by
  have hs : N≤4 → S ⊆ {(N,0),(0,N)} := by
    intro h n hn
    rcases haxis n hn h with hl|hr
    · have hd : n.2=N := by have := hN n hn; unfold pairDegree at this; omega
      simp only [mem_insert,mem_singleton]
      exact Or.inr (Prod.ext hl hd)
    · have hd : n.1=N := by have := hN n hn; unfold pairDegree at this; omega
      simp only [mem_insert,mem_singleton]
      exact Or.inl (Prod.ext hd hr)
  by_cases h3 : N=3
  · subst N
    simpa only [meanWeight,show 3%2≠0 by decide,if_false] using
      pairForm_axis_three S hN (hs (by omega)) c
  by_cases h4 : N=4
  · subst N
    simpa only [meanWeight,show 4%2=0 by decide,if_true] using
      pairForm_axis_four S hN (hs (by omega)) c
  by_cases he : N%2=0
  · rw [meanWeight,if_pos he]
    exact pairForm_degree_six S N hN (by omega) c
  · rw [meanWeight,if_neg he]
    exact pairForm_degree_five S N hN (by omega) c

theorem normalized_moment_supported (S : Finset Index)
    (hhigh : ∀ n ∈ S,3≤pairDegree n)
    (haxis : ∀ n ∈ S,pairDegree n≤4 → n.1=0 ∨ n.2=0)
    (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    normalizedMoment S c a≤(9/25:ℝ)*(∑ n ∈ S,‖c n‖^2)-
      (19/500:ℝ)*(∑ n ∈ S.filter (fun n => pairDegree n%2=0),‖c n‖^2) := by
  rw [normalized_moment_degree_blocks S c ha]
  have hN : ∀ N ∈ S.image pairDegree,
      normalizedMoment (S.filter (fun n => pairDegree n=N)) c a≤
        ∑ n ∈ S.filter (fun n => pairDegree n=N),meanWeight (pairDegree n)*‖c n‖^2 := by
    intro N hN
    obtain ⟨i,hi,he⟩ := mem_image.mp hN
    have hdeg : ∀ n ∈ S.filter (fun n => pairDegree n=N),pairDegree n=N :=
      fun n hn => (mem_filter.mp hn).2
    rw [normalized_moment_block _ N hdeg c ha]
    have hb := pairForm_supported_block _ N hdeg (by rw [←he]; exact hhigh i hi)
      (fun n hn hN => haxis n (mem_filter.mp hn).1 (by rw [hdeg n hn]; exact hN)) c
    rw [mul_sum] at hb
    convert hb using 1
    apply sum_congr rfl
    intro n hn
    rw [hdeg n hn]
  refine (sum_le_sum hN).trans_eq ?_
  rw [sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem pairDegree hn)]
  rw [mul_sum,mul_sum,sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  unfold meanWeight
  split_ifs <;> ring

end Strichartz.SpectralNextIdentificationTwo
