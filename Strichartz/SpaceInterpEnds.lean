module

public import Strichartz.SpaceInterpCut
import all Strichartz.SpaceInterpCut

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Kernel domination and the two boundary estimates -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.SpaceInterp
variable {K : R3 × R3 → ℂ} {D : ℝ} {f g : R3 → ℂ}

def density (K : R3 × R3 → ℂ) (f g : R3 → ℂ) (p : R3 × R3) :=
  K p * f p.1 * g p.2

theorem density_meas (hm : Measurable K) (hf : SpaceCut f) (hg : SpaceCut g) :
    Measurable (density K f g) :=
  (hm.mul (hf.meas.comp measurable_fst)).mul (hg.meas.comp measurable_snd)

private theorem density_bound (hk : ∀ z, ‖K z‖ ≤ D) (p : R3 × R3) :
    ‖density K f g p‖ ≤ D * (‖f p.1‖ * ‖g p.2‖) := by
  rw [density,norm_mul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (hk p) (by positivity)

theorem density_int (hm : Measurable K) (hk : ∀ z, ‖K z‖ ≤ D)
    (hf : SpaceCut f) (hg : SpaceCut g) :
    Integrable (density K f g) (volume.prod volume) := by
  exact (((cut_integrable hf).norm.mul_prod (cut_integrable hg).norm).const_mul D).mono'
    (density_meas hm hf hg).aestronglyMeasurable (ae_of_all _ (density_bound hk))

def family (K : R3 × R3 → ℂ) (f g : R3 → ℂ) (z : ℂ) :=
  ∫ p, K p * deform f z p.1 * deform g z p.2 ∂(volume.prod volume)

def mass (f : R3 → ℂ) := ∫ x, ‖f x‖ ^ (10/7 : ℝ)

theorem mass_nonneg (f : R3 → ℂ) : 0 ≤ mass f :=
  integral_nonneg (fun _ => by positivity)

theorem family_left
    (h2 : ∀ u v : R3 → ℂ, SpaceCut u → SpaceCut v →
      ‖∫ p, K p * u p.1 * v p.2 ∂(volume.prod volume)‖ ≤
        Real.sqrt (∫ x, ‖u x‖^2) * Real.sqrt (∫ x, ‖v x‖^2))
    (hf : SpaceCut f) (hg : SpaceCut g) (z : ℂ) (hz : z.re = 0) :
    ‖family K f g z‖ ≤ Real.sqrt (mass f) * Real.sqrt (mass g) := by
  have he : (5/7 : ℝ) = 1 + (z.re - 2/5) * (5/7) := by rw [hz]; norm_num
  have hp : (0:ℝ) < 5/7 := by norm_num
  have ha (u : R3 → ℂ) : (∫ x, ‖deform u z x‖^2) = mass u := by
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    rw [deform_norm u hp he,← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  simpa only [ha,family] using
    h2 _ _ (deform_cut hf hp he) (deform_cut hg hp he)

theorem family_right (hk : ∀ z, ‖K z‖ ≤ D) (hf : SpaceCut f) (hg : SpaceCut g)
    (z : ℂ) (hz : z.re = 1) :
    ‖family K f g z‖ ≤ D * (mass f * mass g) := by
  have he : (10/7 : ℝ) = 1 + (z.re - 2/5) * (5/7) := by rw [hz]; norm_num
  have hp : (0:ℝ) < 10/7 := by norm_num
  have hu := cut_integrable (deform_cut hf hp he)
  have hv := cut_integrable (deform_cut hg hp he)
  refine le_trans (norm_integral_le_of_norm_le ((hu.norm.mul_prod hv.norm).const_mul D)
    (ae_of_all _ (density_bound (f := deform f z) (g := deform g z) hk))) ?_
  rw [integral_const_mul,integral_prod_mul (fun x => ‖deform f z x‖) (fun y => ‖deform g z y‖)]
  simp only [deform_norm f hp he,deform_norm g hp he,mass,le_refl]

end Strichartz.Free.SpaceInterp
