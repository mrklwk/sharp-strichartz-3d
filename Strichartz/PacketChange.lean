module

public import Strichartz.PacketBasic
import all Strichartz.PacketBasic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The inverse Fourier integral commutes with the packet transformation
-/
noncomputable section
open MeasureTheory Real
open scoped FourierTransform
namespace Strichartz.Free

variable {a : ℝ} {v : R3 → ℂ}

theorem freqMove_mem {e : ENNReal} (hv : MemLp v e volume)
    (ha : 0 < a) (p q : R3) (c : ℂ) : MemLp (freqMove a p q c v) e volume := by
  have h₀ : MemLp v e (volume.map (fun x : R3 => a⁻¹ • x)) := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero ha.ne')]
    exact hv.smul_measure ENNReal.ofReal_ne_top
  have h₁ := (memLp_map_measure_iff h₀.aestronglyMeasurable
    (measurable_const_smul a⁻¹).aemeasurable).mp h₀
  have h₂ : MemLp (fun x => v (a⁻¹ • (x-p))) e volume :=
    h₁.comp_measurePreserving (measurePreserving_sub_right volume p)
  let k : ℂ := c * ↑(a^(3/2:ℝ)) / ↑(a^3)
  have hm : Continuous (fun x => k * carrier (a⁻¹ • (x-p)) q) := by
    unfold carrier
    fun_prop
  apply (h₂.const_mul k).congr_norm (hm.aestronglyMeasurable.mul h₂.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply,norm_mul,carrier_norm,mul_one]

theorem freqMove_integrable (hv : Integrable v)
    (ha : 0 < a) (p q : R3) (c : ℂ) : Integrable (freqMove a p q c v) :=
  memLp_one_iff_integrable.mp (freqMove_mem (memLp_one_iff_integrable.mpr hv) ha p q c)

theorem affine_integral (ha : 0 < a) (p : R3) (F : R3 → ℂ) :
    (∫ ξ, F ξ) = ((a^3:ℝ):ℂ) * ∫ η, F (a • η+p) := by
  let f := fun x => F (x+p)
  have hh : (∫ x, f (a • x)) = ∫ x, f x ∂Measure.map (fun x => a • x) volume :=
    (integral_map_equiv (Homeomorph.smul (isUnit_iff_ne_zero.2 ha.ne').unit).toMeasurableEquiv f).symm
  rw [Measure.map_addHaar_smul volume ha.ne',dim_R3,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (by positivity),
    show (∫ x, f x) = ∫ x, F x from integral_add_right_eq_self F p] at hh
  change (∫ x, f (a • x)) = ((↑((a^3)⁻¹):ℂ)) * ∫ x, F x at hh
  change _ = _ * ∫ x, f (a • x)
  rw [hh,Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 ha.ne')),one_mul]

theorem inverse_freqMove (ha : 0 < a) (p q : R3) (c : ℂ) (v : R3 → ℂ) :
    𝓕⁻ (freqMove a p q c v) = move a p q c (𝓕⁻ v) := by
  funext x
  rw [fourierInv_eq',affine_integral ha p,move,fourierInv_eq']
  let F := fun η : R3 => carrier (a • η+p) x * freqMove a p q c v (a • η+p)
  let G := fun η : R3 => carrier η (a • x+q) * v η
  change ((a^3:ℝ):ℂ) * (∫ η, F η) =
    (c * ↑(a^(3/2:ℝ)) * carrier p x) * (∫ η, G η)
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  unfold F G
  rw [freqMove_cancel ha]
  have hn : ((a^3:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 ha.ne')
  field_simp
  linear_combination (c * v η) * carrier_affine a p q x η

end Strichartz.Free
