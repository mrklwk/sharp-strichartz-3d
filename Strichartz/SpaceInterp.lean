module

public import Strichartz.SpaceInterpEnds
import all Strichartz.SpaceInterpEnds
public import Strichartz.SpaceInterpMoment
import all Strichartz.SpaceInterpMoment

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Bilinear spatial interpolation at exponent 10/7

On the line Re z = 0 use the L² estimate. On the line Re z = 1
bound the kernel pointwise. The value at 2/5 recovers the input form.
-/
noncomputable section
open MeasureTheory Complex.HadamardThreeLines
namespace Strichartz.Free
namespace SpaceInterp

private theorem powers {a b D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < D) :
    (Real.sqrt a * Real.sqrt b) ^ (1 - 2/5 : ℝ) * (D * (a*b)) ^ (2/5 : ℝ) =
      D ^ (2/5 : ℝ) * a ^ (7/10 : ℝ) * b ^ (7/10 : ℝ) := by
  have h {x : ℝ} (hx : 0 ≤ x) :
      (Real.sqrt x) ^ (1 - 2/5 : ℝ) * x ^ (2/5 : ℝ) = x ^ (7/10 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx,← Real.rpow_add_of_nonneg hx
      (by norm_num : (0:ℝ) ≤ (1 / 2) * (1 - 2/5)) (by norm_num : (0:ℝ) ≤ 2/5)]
    norm_num
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.mul_rpow hd.le (mul_nonneg ha hb), Real.mul_rpow ha hb,← h ha,← h hb]
  ring

private theorem analytic_family {K : R3 × R3 → ℂ} {D : ℝ}
    (hm : Measurable K) (hk : ∀ z, ‖K z‖ ≤ D)
    {f g : R3 → ℂ} (hf : SpaceCut f) (hg : SpaceCut g) :
    Differentiable ℂ (family K f g) ∧
      BddAbove ((norm ∘ family K f g) '' verticalClosedStrip 0 1) := by
  let c := fun p : R3 × R3 => slope f p.1 + slope g p.2
  have hc : Measurable c :=
    ((slope_meas hf).comp measurable_fst).add ((slope_meas hg).comp measurable_snd)
  obtain ⟨C,_,hC⟩ := slope_bound hf
  obtain ⟨B,_,hB⟩ := slope_bound hg
  have hb : ∀ p, |c p| ≤ C+B :=
    fun p => (abs_add_le _ _).trans (add_le_add (hC p.1) (hB p.2))
  have he : family K f g =
      fun z => ∫ p, expo (density K f g) c z p ∂(volume.prod volume) := by
    funext z
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    dsimp only
    rw [expo,density,deform,deform]
    dsimp only [c]
    rw [Complex.ofReal_add,mul_add,Complex.exp_add]
    ring
  rw [he]
  have hi := density_int hm hk hf hg
  exact ⟨expo_diff (density_meas hm hf hg) hi hc hb,expo_bdd hi hb⟩

end SpaceInterp
open SpaceInterp

theorem space_interp {K : R3 × R3 → ℂ} {D : ℝ} (hd : 0 < D)
    (hm : Measurable K) (hk : ∀ z, ‖K z‖ ≤ D)
    (h2 : ∀ f g : R3 → ℂ, SpaceCut f → SpaceCut g →
      ‖∫ z, K z * f z.1 * g z.2 ∂(volume.prod volume)‖ ≤
        Real.sqrt (∫ x, ‖f x‖^2) * Real.sqrt (∫ x, ‖g x‖^2))
    {f g : R3 → ℂ} (hf : SpaceCut f) (hg : SpaceCut g) :
    ‖∫ z, K z * f z.1 * g z.2 ∂(volume.prod volume)‖ ≤
      D^(2/5:ℝ) * (∫ x, ‖f x‖^(10/7:ℝ))^(7/10:ℝ) *
        (∫ x, ‖g x‖^(10/7:ℝ))^(7/10:ℝ) := by
  obtain ⟨hdiff,hb⟩ := analytic_family hm hk hf hg
  have hz : (↑(2/5:ℝ) : ℂ) ∈ verticalClosedStrip 0 1 := by
    change (↑(2/5:ℝ) : ℂ).re ∈ Set.Icc (0:ℝ) 1
    norm_num [Set.mem_Icc]
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' (family K f g) hz
    hdiff.diffContOnCl hb (fun z hz => family_left h2 hf hg z hz)
      (fun z hz => family_right hk hf hg z hz)
  rw [Complex.ofReal_re,powers (mass_nonneg f) (mass_nonneg g) hd,
      family,deform_center,deform_center] at h
  exact h

end Strichartz.Free
