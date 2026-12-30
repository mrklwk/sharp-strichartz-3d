module

public import Strichartz.PacketDirectPoint
import all Strichartz.PacketDirectPoint
public import Strichartz.PacketDirectIntegral
import all Strichartz.PacketDirectIntegral
public import Strichartz.PacketDirectScale
import all Strichartz.PacketDirectScale

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The sharp three-dimensional inequality near the Gaussian family

The proximity assumption concerns one normalized Gaussian. Passing to a
closest Gaussian can only improve the overlap. The direct comparison then
gives a strict inequality for every nonzero residual, including the endpoint
of the specified neighborhood.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ENNReal
namespace Strichartz.Free.Gauss
open Lens Variational

theorem near_sharp_unit {f : H} (hf : ‖f‖ = 1)
    (ho : ∃ g : H, Gaussian g ∧ 256/257 ≤ ‖⟪f,g⟫_ℂ‖^2) :
    J f ≤ Lens.constant ∧ (J f = Lens.constant → Gaussian f) := by
  obtain ⟨u,hu,hi⟩ := ho
  have hl : Large f := ⟨u,hu,lt_of_lt_of_le (by norm_num) hi⟩
  obtain ⟨g,c,s,a,_⟩ := closest_at_level hf hl
  have hmax : ‖⟪f,u⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖ :=
    le_of_mul_le_mul_left ((a.max _ hu).trans_eq a.norm_ip.symm) a.pos
  have ht := mul_le_mul_of_nonneg_left
    (hi.trans (pow_le_pow_left₀ (norm_nonneg _) hmax 2)) (sq_nonneg c)
  rw [← mul_pow,a.norm_ip,one_pow,a.scale] at ht
  have hb : s ≤ 1/256 := by linarith only [ht]
  rcases a.nonneg.eq_or_lt with hz | hs
  · rw [a.eq_zero hz.symm]
    exact ⟨a.gauss.value_eq.le,fun _ => a.gauss⟩
  have hd := direct_drop a hs hb (direct_integral direct_point a)
  exact ⟨hd.le,fun he => (hd.ne he).elim⟩

theorem near_sharp {f : H} (hf : f ≠ 0)
    (ho : ∃ g : H, Gaussian g ∧ 256/257*‖f‖^2 ≤ ‖⟪f,g⟫_ℂ‖^2) :
    J f ≤ Lens.constant * ‖f‖^(10/3:ℝ) ∧
      (J f = Lens.constant * ‖f‖^(10/3:ℝ) ↔ ExponentialGaussian f) := by
  have hn := norm_pos_iff.mpr hf
  have hc : (↑‖f‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  let u := (↑‖f‖:ℂ)⁻¹ • f
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hn.le,inv_mul_cancel₀ hn.ne']
  have hs : (↑‖f‖:ℂ) • u = f := smul_inv_smul₀ hc f
  have hj := Variational.scale ‖f‖ hn.le u
  rw [hs] at hj
  obtain ⟨g,hg,hi⟩ := ho
  have hnorm : ‖⟪f,g⟫_ℂ‖ = ‖f‖*‖⟪u,g⟫_ℂ‖ := by
    calc
      ‖⟪f,g⟫_ℂ‖ = ‖⟪(↑‖f‖:ℂ) • u,g⟫_ℂ‖ := by rw [hs]
      _ = _ := by rw [inner_smul_left,norm_mul,RCLike.norm_conj,
        Complex.norm_real,Real.norm_of_nonneg hn.le]
  rw [hnorm,mul_pow,mul_comm (256/257:ℝ)] at hi
  obtain ⟨hb,he⟩ := near_sharp_unit hu ⟨g,hg,le_of_mul_le_mul_left hi (by positivity)⟩
  refine ⟨?_,?_,fun h => h.sharp_mass hf⟩
  · rw [hj,mul_comm Lens.constant]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  intro h
  rw [hj,mul_comm Lens.constant] at h
  have heq := mul_left_cancel₀ (by positivity : ‖f‖^(10/3:ℝ) ≠ 0) h
  exact hs ▸ (he heq).exponential.smul hc

variable {f : H} (hf : f ≠ 0)
  (ho : ∃ g : H, Gaussian g ∧ 256/257*‖f‖^2 ≤ ‖⟪f,g⟫_ℂ‖^2)
  {u : ℝ × R3 → ℂ} (hm : Measurable u)
  (hu : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f))

include hf ho hm hu

theorem near_sharp_iterated :
    (∀ᵐ t ∂volume, Integrable (fun x => ‖u (t,x)‖^(10/3:ℝ))) ∧
    Integrable (fun t => ∫ x, ‖u (t,x)‖^(10/3:ℝ)) ∧
    (∫ t : ℝ, ∫ x : R3, ‖u (t,x)‖^(10/3:ℝ)) ≤
      (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ)*‖f‖^(10/3:ℝ) ∧
    ((∫ t : ℝ, ∫ x : R3, ‖u (t,x)‖^(10/3:ℝ)) =
      (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ)*‖f‖^(10/3:ℝ) ↔ ExponentialGaussian f) := by
  obtain ⟨hi,he⟩ := spacetime_mass hm hu
  rw [Measure.volume_eq_prod] at hi he
  rw [integral_prod _ hi] at he
  rw [he]
  exact ⟨hi.prod_right_ae,hi.integral_prod_left,near_sharp hf ho⟩

theorem near_sharp_norm :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) := by
  rw [eLpNorm_congr_ae (unique_version hm hu)]
  change eLpNorm (rep f) q volume ≤ ENNReal.ofReal (Lens.constant^(3/10:ℝ) * ‖f‖)
  rw [norm_mass (finite f)]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.rpow_le_rpow (nonneg f) (near_sharp hf ho).1
    (by norm_num : (0:ℝ) ≤ 3/10)
  rw [Real.mul_rpow constant_pos.le (by positivity),← Real.rpow_mul (norm_nonneg _),
    show (10/3:ℝ)*(3/10) = 1 by norm_num,Real.rpow_one] at h
  exact h

theorem near_sharp_norm_eq :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume =
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) ↔
        ExponentialGaussian f := by
  rw [eLpNorm_congr_ae (unique_version hm hu)]
  change eLpNorm (rep f) q volume = ENNReal.ofReal (Lens.constant^(3/10:ℝ) * ‖f‖) ↔ _
  rw [norm_mass (finite f)]
  have ht : Lens.constant^(3/10:ℝ)*‖f‖ =
      (Lens.constant * ‖f‖^(10/3:ℝ))^(3/10:ℝ) := by
    rw [Real.mul_rpow constant_pos.le (by positivity),← Real.rpow_mul (norm_nonneg _),
      show (10/3:ℝ)*(3/10) = 1 by norm_num,Real.rpow_one]
  rw [ht]
  change ENNReal.ofReal ((J f)^(3/10:ℝ)) = _ ↔ _
  have h₁ : 0 ≤ J f := nonneg f
  have h₂ := Lens.constant_pos
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity),
    Real.rpow_left_inj h₁ (by positivity) (by norm_num)]
  exact (near_sharp hf ho).2

end Strichartz.Free.Gauss
