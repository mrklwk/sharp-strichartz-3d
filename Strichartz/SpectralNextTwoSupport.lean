module

public import Strichartz.SpectralNextTwoMean
import all Strichartz.SpectralNextTwoMean

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Arbitrary finite truncations may retain zero low coefficients. -/
noncomputable section
open MeasureTheory Finset Real
namespace Strichartz.SpectralNextIdentificationTwo

theorem finiteWave_nonzero_filter (S : Finset Index) (c : Index → ℂ)
    (a : ℂ) (t : ℝ) (x : Space) :
    finiteWave (S.filter (fun n => c n≠0)) c a t x=finiteWave S c a t x := by
  unfold finiteWave
  rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  by_cases h : c n=0 <;> simp [h]

theorem normalized_moment_nonzero_filter (S : Finset Index) (c : Index → ℂ) (a : ℂ) :
    normalizedMoment (S.filter (fun n => c n≠0)) c a=normalizedMoment S c a := by
  unfold normalizedMoment
  simp only [finiteWave_nonzero_filter]

theorem norm_sum_nonzero_filter (S : Finset Index) (c : Index → ℂ) :
    (∑ n ∈ S.filter (fun n => c n≠0),‖c n‖^2)=∑ n ∈ S,‖c n‖^2 := by
  rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  by_cases h : c n=0 <;> simp [h]

theorem even_norm_sum_nonzero_filter (S : Finset Index) (c : Index → ℂ) :
    (∑ n ∈ (S.filter (fun n => c n≠0)).filter (fun n => pairDegree n%2=0),‖c n‖^2)=
      ∑ n ∈ S.filter (fun n => pairDegree n%2=0),‖c n‖^2 := by
  have he : (S.filter (fun n => c n≠0)).filter (fun n => pairDegree n%2=0)=
      (S.filter (fun n => pairDegree n%2=0)).filter (fun n => c n≠0) := by
    ext n
    simp only [mem_filter]
    tauto
  rw [he,norm_sum_nonzero_filter]

theorem normalized_moment_supported_coefficients (S : Finset Index) (c : Index → ℂ)
    (hhigh : ∀ n ∈ S,c n≠0 → 3≤pairDegree n)
    (haxis : ∀ n ∈ S,c n≠0 → pairDegree n≤4 → n.1=0 ∨ n.2=0)
    {a : ℂ} (ha : 0<a.re) :
    normalizedMoment S c a≤(9/25:ℝ)*(∑ n ∈ S,‖c n‖^2)-
      (19/500:ℝ)*(∑ n ∈ S.filter (fun n => pairDegree n%2=0),‖c n‖^2) := by
  have h := normalized_moment_supported (S.filter (fun n => c n≠0))
    (fun n hn => hhigh n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    (fun n hn => haxis n (mem_filter.mp hn).1 (mem_filter.mp hn).2) c ha
  rw [normalized_moment_nonzero_filter,norm_sum_nonzero_filter,
    even_norm_sum_nonzero_filter] at h
  exact h

end Strichartz.SpectralNextIdentificationTwo
