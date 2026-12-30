module

public import Strichartz.OscMoment
import all Strichartz.OscMoment

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Time averaging the mixed oscillator expansion

The spatial pairing already identifies the angular, sign and sum-mode
indices. Integrating the time phase identifies the remaining total degree.
The surviving real terms have exactly the Schur matrix coefficients.
-/
noncomputable section
open MeasureTheory Finset Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Signed
open OscTime Projection.Schur

private theorem sum_average {ι : Type} (s : Finset ι) {F : ι → ℝ → ℂ} {G : ι → ℝ}
    (h : ∀ i ∈ s, Integrable (F i) ∧ (∫ t, (F i t).re) = G i) :
    Integrable (fun t => ∑ i ∈ s, F i t) ∧
      (∫ t, (∑ i ∈ s, F i t).re) = ∑ i ∈ s, G i := by
  refine ⟨integrable_finsetSum _ (fun i hi => (h i hi).1),?_⟩
  simp_rw [Complex.re_sum]
  erw [integral_finsetSum _ (fun i hi => (h i hi).1.re)]
  exact sum_congr rfl fun i hi => (h i hi).2

variable {a : ℂ} (ha : 0 < a.re)
include ha

private theorem phase_integrable (i j : ℕ) :
    Integrable (fun t => (μ a t:ℂ) * (ρ a t ^ i * conj (ρ a t) ^ j)) := by
  have hc := ρ_cont ha
  have hm := μ_cont ha
  refine (μ_integrable ha).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with t
  simp [norm_pow,ρ_norm ha,Real.norm_of_nonneg (μ_pos ha t).le]

theorem entry_average (D : Hermites.Index → Block) (T S : Hermites.Index) (i j : ℕ) :
    Integrable (mixedEntry a D T S i j) ∧
      (∫ t, (mixedEntry a D T S i j t).re) =
        if S = T then Projection.Schur.U T.1 T.2.1 i j *
          (conj ((D T).a i) * (D T).a j).re else 0 := by
  unfold mixedEntry
  by_cases h : T.2 = S.2
  · simp only [if_pos h]
    have hm := (phase_integrable ha S.1 T.1).mul_const
      ((D T).a i * conj ((D S).a j) *
        (↑(√(b (T.1-i) * b (S.1-j)) * V Projection.Schur.q T.2.1 i j):ℂ))
    refine ⟨hm,?_⟩
    erw [integral_re hm,integral_mul_const _
      (fun t => (μ a t:ℂ) * (ρ a t ^ S.1 * conj (ρ a t) ^ T.1)),moment ha]
    by_cases hs : S = T
    · subst S
      simp only [RCLike.re_to_complex,if_true,one_mul,Projection.Schur.U,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,Complex.conj_im,Complex.conj_re]
      ring
    · have hne : S.1 ≠ T.1 := fun he => hs (Prod.ext he h.symm)
      simp [hs,hne]
  · have hne : S ≠ T := fun he => h (congrArg Prod.snd he.symm)
    simp [h,hne]

theorem mixed_average (D : Hermites.Index → Block) (N : ℕ) :
    Integrable (mixedTime a D N) ∧
      (∫ t, (mixedTime a D N t).re) =
        ∑ T ∈ blockBox N, Projection.Schur.form T.1 T.2.1 (D T).a := by
  unfold mixedTime Projection.Schur.form
  refine sum_average _ fun T hT => ?_
  refine sum_average _ fun i _ => ?_
  have hs := sum_average (blockBox N) fun S _ =>
    sum_average (range (S.1+1)) fun j _ => entry_average ha D T S i j
  refine ⟨hs.1,hs.2.trans ?_⟩
  rw [sum_eq_single_of_mem T hT]
  · simp
  · intro S _ hne
    simp [hne]

end Strichartz.Free.Gauss.Signed
