module

public import Strichartz.Packet
import all Strichartz.Packet
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import all Mathlib.MeasureTheory.Function.ContinuousMapDense

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Detecting a large value on a fixed ball

This applies independently to a unit vector and its Fourier transform.
The test function need only belong to L².
-/
noncomputable section
open MeasureTheory Real
open scoped ENNReal InnerProductSpace
namespace Strichartz.Free.Gauss

theorem detect (f : H) {η : ℝ} (hη : 0 < η) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ g : H, ‖g‖ = 1 → η ≤ ‖⟪f,g⟫_ℂ‖ →
      ∀ v : R3 → ℝ, (∀ᵐ x ∂volume, ‖g x‖^4 = v x) →
      ∃ x, ‖x‖ ≤ R ∧ δ ≤ v x := by
  obtain ⟨w,hw,hd,hc,hm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (by positivity : ENNReal.ofReal (η/2) ≠ 0)
  let u : H := hm.toLp w
  have he : ⇑u =ᵐ[volume] w := hm.coeFn_toLp
  have hu : ‖f-u‖ ≤ η/2 := by
    have eq : ⇑(f-u) =ᵐ[volume] ⇑f - w := by
      filter_upwards [Lp.coeFn_sub f u,he] with x hx hx'
      simp only [hx,Pi.sub_apply,hx']
    rw [Lp.norm_def, eLpNorm_congr_ae eq]
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ η/2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  obtain ⟨R,hR⟩ := hw.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn (s := tsupport w))
  let B := ∫ x, ‖w x‖
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  let d := η/2/(B+1)
  have hp : 0 < d := by unfold d; positivity
  have hdB : d * B < η/2 := by
    have ht : d*(B+1) = η/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨|R|+1,d^4,by positivity,by positivity,?_⟩
  intro g hg hip v hv
  by_contra! h
  have hi : ‖⟪u,g⟫_ℂ‖ ≤ d*B := by
    rw [L2.inner_def,show d*B = ∫ x, d*‖w x‖ from (integral_const_mul _ _).symm]
    refine norm_integral_le_of_norm_le ((hc.integrable_of_hasCompactSupport hw).norm.const_mul d) ?_
    filter_upwards [he,hv] with x hx hx'
    rw [hx]
    by_cases hz : w x = 0
    · simp [hz]
    have hr : ‖x‖ ≤ R := hR x (subset_tsupport w hz)
    have hs : ‖g x‖ ≤ d := by
      by_contra! hgt
      exact (h x (by linarith [le_abs_self R])).not_ge (hx' ▸ pow_le_pow_left₀ hp.le hgt.le 4)
    exact (norm_inner_le_norm (w x) (g x)).trans
      ((mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hsub : ‖⟪f,g⟫_ℂ-⟪u,g⟫_ℂ‖ ≤ η/2 := by
    rw [← inner_sub_left]
    simpa only [hg,mul_one] using (norm_inner_le_norm (𝕜 := ℂ) (f-u) g).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg g))
  linarith [norm_sub_norm_le ⟪f,g⟫_ℂ ⟪u,g⟫_ℂ]

end Strichartz.Free.Gauss
