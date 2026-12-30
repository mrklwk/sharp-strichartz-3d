module

public import Strichartz.GroundSpectralMoments29
import all Strichartz.GroundSpectralMoments29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Null-set modification removes the artificial requirement that spatial
moments exist at every time. All time integrals are preserved. -/
noncomputable section
open MeasureTheory
namespace Strichartz.LineVariation

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {μ : Measure T} {ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
/-- Enforce an almost-everywhere section property at every time without
changing any time integral of a functional of that section. -/
theorem measurable_section_modification {Y : T × X → ℂ}
    {P : (X → ℂ) → Prop} (hY : Measurable Y) (hzero : P (fun _ => 0))
    (hP : ∀ᵐ t ∂μ, P (fun x => Y (t,x))) :
    ∃ Z : T × X → ℂ, Measurable Z ∧
      (∀ t, P (fun x => Z (t,x))) ∧
      ∀ᵐ t ∂μ, (fun x => Z (t,x)) = (fun x => Y (t,x)) := by
  classical
  obtain ⟨E, hsub, hE, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let Z : T × X → ℂ := fun z => if z.1 ∈ E then 0 else Y z
  refine ⟨Z, ?_, ?_, ?_⟩
  · exact measurable_const.ite (hE.preimage measurable_fst) hY
  · intro t
    by_cases ht : t ∈ E
    · simpa only [Z, if_pos ht] using hzero
    · have hp : P (fun x => Y (t,x)) := by
        by_contra hn
        exact ht (hsub hn)
      simpa only [Z, if_neg ht] using hp
  · have he : ∀ᵐ t ∂μ, t ∉ E := by
      simpa only [ae_iff, not_not,Set.setOf_mem_eq] using hnull
    filter_upwards [he] with t ht
    simp only [Z, if_neg ht]

/-- The source estimate with spatial hypotheses required only almost everywhere. -/
theorem source_from_spectral_moments_ae {Y : T × X → ℂ} {s v : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1/3) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hY : Measurable Y)
    (h₂ : ∀ᵐ t ∂μ, Integrable (fun x => ‖Y (t,x)‖^2) ν)
    (hp : ∀ᵐ t ∂μ, Integrable (fun x => ‖Y (t,x)‖^(10/3:ℝ)) ν)
    (hR₂ : Integrable (fun t => (secondMoment ν Y t)^2) μ)
    (hA : Integrable (fun t => (∫ x, ‖Y (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ)) μ)
    (hmean : (∫ t, secondMoment ν Y t ∂μ) ≤ 9/25-19/500*v^2)
    (hsecond : (∫ t, (secondMoment ν Y t)^2 ∂μ) ≤ 3/10)
    (hhigh : (∫ t, (∫ x, ‖Y (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤ 21/20)
    (hLinf : ∀ᵐ t ∂μ, |linearMoment ν Y t| ≤ 41/100)
    (hL0 : (∫ t, linearMoment ν Y t ∂μ)=0)
    (hC0 : (∫ t, squareMoment ν Y t ∂μ)=0)
    (hL₂ : (∫ t, (linearMoment ν Y t)^2 ∂μ)≤(229/1000*v)^2)
    (hC₂ : (∫ t, (squareMoment ν Y t)^2 ∂μ)≤3/20) :
    (∫ t, (max (∫ x, sourceIntegrand s (Y (t,x)) ∂ν) 0)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤
      Strichartz.Free.LineScalar.R s := by
  let P : (X → ℂ) → Prop := fun f =>
    Integrable (fun x => ‖f x‖^2) ν ∧
    Integrable (fun x => ‖f x‖^(10/3:ℝ)) ν ∧
    |7/3*(∫ x, (f x).re ∂ν)| ≤ 41/100
  have hzero : P (fun _ => 0) := by
    dsimp [P]
    norm_num
  have hP : ∀ᵐ t ∂μ, P (fun x => Y (t,x)) := by
    filter_upwards [h₂, hp, hLinf] with t h₂t hpt hLt
    exact ⟨h₂t, hpt, hLt⟩
  obtain ⟨Z, hZ, hZP, hZY⟩ := measurable_section_modification hY hzero hP
  have heq (F : (X → ℂ) → ℝ) :
      (∫ t, F (fun x => Z (t,x)) ∂μ) = (∫ t, F (fun x => Y (t,x)) ∂μ) := by
    apply integral_congr_ae
    filter_upwards [hZY] with t ht
    rw [ht]
  have hi (F : (X → ℂ) → ℝ) (hF : Integrable (fun t => F (fun x => Y (t,x))) μ) :
      Integrable (fun t => F (fun x => Z (t,x))) μ := by
    apply hF.congr
    filter_upwards [hZY] with t ht
    rw [ht]
  have hr₂ : Integrable (fun t => (secondMoment ν Z t)^2) μ :=
    hi (fun f => (∫ x, ‖f x‖^2 ∂ν)^2) hR₂
  have ha : Integrable (fun t => (∫ x, ‖Z (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ)) μ :=
    hi (fun f => (∫ x, ‖f x‖^(10/3:ℝ) ∂ν)^(3/2:ℝ)) hA
  have hm : (∫ t, secondMoment ν Z t ∂μ) ≤ 9/25-19/500*v^2 := by
    change (∫ t, (∫ x, ‖Z (t,x)‖^2 ∂ν) ∂μ) ≤ _
    rw [heq (fun f => ∫ x, ‖f x‖^2 ∂ν)]
    exact hmean
  have hs₂ : (∫ t, (secondMoment ν Z t)^2 ∂μ) ≤ 3/10 := by
    change (∫ t, (∫ x, ‖Z (t,x)‖^2 ∂ν)^2 ∂μ) ≤ _
    rw [heq (fun f => (∫ x, ‖f x‖^2 ∂ν)^2)]
    exact hsecond
  have hh : (∫ t, (∫ x, ‖Z (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤ 21/20 := by
    rw [heq (fun f => (∫ x, ‖f x‖^(10/3:ℝ) ∂ν)^(3/2:ℝ))]
    exact hhigh
  have hl₀ : (∫ t, linearMoment ν Z t ∂μ)=0 := by
    change (∫ t, 7/3*(∫ x, (Z (t,x)).re ∂ν) ∂μ)=0
    rw [heq (fun f => 7/3*(∫ x, (f x).re ∂ν))]
    exact hL0
  have hc₀ : (∫ t, squareMoment ν Z t ∂μ)=0 := by
    change (∫ t, (∫ x, ((Z (t,x))^2).re ∂ν) ∂μ)=0
    rw [heq (fun f => ∫ x, ((f x)^2).re ∂ν)]
    exact hC0
  have hl₂ : (∫ t, (linearMoment ν Z t)^2 ∂μ)≤(229/1000*v)^2 := by
    change (∫ t, (7/3*(∫ x, (Z (t,x)).re ∂ν))^2 ∂μ) ≤ _
    rw [heq (fun f => (7/3*(∫ x, (f x).re ∂ν))^2)]
    exact hL₂
  have hc₂ : (∫ t, (squareMoment ν Z t)^2 ∂μ)≤3/20 := by
    change (∫ t, (∫ x, ((Z (t,x))^2).re ∂ν)^2 ∂μ) ≤ _
    rw [heq (fun f => (∫ x, ((f x)^2).re ∂ν)^2)]
    exact hC₂
  have h := source_from_spectral_moments hs hs' hv hv' hZ
    (fun t => (hZP t).1) (fun t => (hZP t).2.1) hr₂ ha hm hs₂ hh
    (fun t => (hZP t).2.2) hl₀ hc₀ hl₂ hc₂
  rw [heq (fun f => (max (∫ x, sourceIntegrand s (f x) ∂ν) 0)^(3/2:ℝ))] at h
  exact h

end Strichartz.LineVariation
