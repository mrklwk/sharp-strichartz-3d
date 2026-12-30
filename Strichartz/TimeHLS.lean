module

public import Strichartz.TimeKernel
import all Strichartz.TimeKernel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The time Hardy–Littlewood–Sobolev estimate for the three-dimensional free flow -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
namespace Time

def majorant (B : ℝ → ℝ) (z : ℝ × ℝ) := kernel (B z.1) (z.1 - z.2)

theorem majorant_integral {B : ℝ → ℝ} (hm : Measurable B)
    (hp : ∀ t, 0 ≤ B t) (hi : Integrable B) :
    Integrable (majorant B) (volume.prod volume) ∧
    (∫ z, majorant B z ∂volume.prod volume) = (∫ t, B t) * (∫ r, profile r) := by
  have hme : Measurable (majorant B) :=
    ((hm.comp measurable_fst).pow_const (2:ℕ)).mul
      (profile_measurable.comp ((hm.comp measurable_fst).mul
        (measurable_fst.sub measurable_snd)))
  have hf : Integrable (majorant B) (volume.prod volume) := by
    refine (integrable_prod_iff hme.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact Filter.Eventually.of_forall fun t => kernel_integrable (B t) t
    · apply (hi.mul_const (∫ r, profile r)).congr
      refine Filter.Eventually.of_forall fun t => ?_
      simp only [majorant,Real.norm_of_nonneg (kernel_nonneg _ _),kernel_integral (hp t)]
  refine ⟨hf,?_⟩
  rw [integral_prod _ hf]
  have ht (t : ℝ) := kernel_integral (hp t) t
  simp only [majorant,ht,integral_mul_const]

theorem estimate {B : ℝ → ℝ} (hm : Measurable B) (hp : ∀ t, 0 ≤ B t)
    (hi : Integrable B) {K : ℝ × ℝ → ℝ} (hiK : Integrable K (volume.prod volume))
    (hle : ∀ᵐ z ∂volume.prod volume, K z ≤
      (B z.1)^(7/10:ℝ) * (B z.2)^(7/10:ℝ) * |z.1-z.2|^(-(3/5):ℝ)) :
    (∫ z, K z ∂volume.prod volume) ≤
      (∫ t, B t)^2 + 2 * (∫ t, B t) * (∫ r, profile r) := by
  obtain ⟨hf,he⟩ := majorant_integral hm hp hi
  have hh := (hi.mul_prod hi).add hf
  have hbound : K ≤ᵐ[volume.prod volume]
      ((fun z : ℝ × ℝ => B z.1 * B z.2) + majorant B) + (majorant B ∘ Prod.swap) := by
    filter_upwards [hle] with z hz
    exact hz.trans (pointwise (hp z.1) (hp z.2) z.1 z.2)
  refine (integral_mono_ae hiK (hh.add hf.swap) hbound).trans ?_
  rw [integral_add' hh hf.swap,integral_add' (hi.mul_prod hi) hf]
  simp only [Function.comp_apply]
  rw [integral_prod_mul,integral_prod_swap,he]
  exact le_of_eq (by ring)

end Time

theorem time_hls : ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ → ℝ, Measurable B →
    (∀ t, 0 ≤ B t) → Integrable B → (∫ t, B t) ≤ 1 →
    ∀ K : ℝ × ℝ → ℝ, Integrable K (volume.prod volume) →
      (∀ᵐ z ∂volume.prod volume, K z ≤
        (B z.1)^(7/10:ℝ) * (B z.2)^(7/10:ℝ) * |z.1-z.2|^(-(3/5):ℝ)) →
      (∫ z, K z ∂volume.prod volume) ≤ C := by
  refine ⟨15,by norm_num,?_⟩
  intro B hm hp hi hB K hiK hle
  apply (Time.estimate hm hp hi hiK hle).trans
  rw [Time.profile_integral]
  linarith only [hB,pow_le_one₀ (integral_nonneg hp) hB (n := 2)]

end Strichartz.Free
