module

public import Strichartz.SharpGaussPureLens
import all Strichartz.SharpGaussPureLens

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The modulus of the packet in its own lens coordinates -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss
open Lens

private theorem ground_time {θ : ℝ} (hθ : θ ∈ window) :
    ∀ᵐ x ∂(volume : Measure Lens.Space),
      ‖U gaussian (time θ,x)‖ = (cos θ)^(3/2:ℝ) * ‖ground (cos θ • x)‖ := by
  have hc := cos_pos_of_mem_Ioo hθ
  have hd : 1+4*(time θ)^2 = (cos θ^2)⁻¹ := by
    rw [time,Real.tan_eq_sin_div_cos]
    field_simp
    linarith only [Real.sin_sq_add_cos_sq θ]
  have hr : (1+4*(time θ)^2)^(-3/4:ℝ) = (cos θ)^(3/2:ℝ) := by
    rw [hd,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast_mul hc.le]
    norm_num
  filter_upwards [gaussian_profile.formula (time θ)] with x hx
  have hs : radiusSq (cos θ • x) = (cos θ)^2 * radiusSq x := by
    simp only [radiusSq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have he : -radiusSq x/(2*(1+4*(time θ)^2)) = -radiusSq (cos θ • x)/2 := by
    rw [hs,hd]
    field_simp
  rw [hx,hr,he,ground_norm]
  ring

theorem packet_norm {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)
    {θ : ℝ} (hθ : θ ∈ window) :
    ∀ᵐ x ∂(volume : Measure Lens.Space), ‖U (wave ha b p q γ) (back a b θ,x)‖ =
      (a*cos θ)^(3/2:ℝ) * ‖ground ((a*cos θ) • x + cos θ • plain (drift a (back a b θ) p q))‖ := by
  letI := Lens.haar
  have ht := (measurePreserving_add_right volume (plain (drift a (back a b θ) p q))).quasiMeasurePreserving.ae
    (ground_time hθ)
  filter_upwards [wave_spacetime ha (back a b θ) b p q hγ,
    (Measure.quasiMeasurePreserving_smul volume ha.ne').ae ht] with x hx hx'
  rw [hx,back_eq ha,hx',smul_add,smul_smul,mul_comm (cos θ) a,
    Real.mul_rpow ha.le (cos_pos_of_mem_Ioo hθ).le,mul_assoc]

end Strichartz.Free.Gauss
