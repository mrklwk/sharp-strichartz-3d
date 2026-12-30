module

public import Strichartz.RadialCovariance30Base
import all Strichartz.RadialCovariance30Base

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Normalized signed spatial dilations of the actual L2 spaces. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.RadialCovariance

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem dilation_mem {r : ℝ} (hr : r≠0) (f : DimFlow.Input E) :
    MemLp (fun x => (Real.sqrt |r^(Module.finrank ℝ E)|:ℂ)*f (r • x)) 2 volume := by
  have h₀ : MemLp (⇑f) 2 (volume.map (fun x : E => r • x)) := by
    rw [Measure.map_addHaar_smul volume hr]
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  have h₁ := (memLp_map_measure_iff h₀.aestronglyMeasurable
    (measurable_const_smul r).aemeasurable).mp h₀
  exact h₁.const_mul _

def dilateVector {r : ℝ} (hr : r≠0) (f : DimFlow.Input E) : DimFlow.Input E :=
  (dilation_mem hr f).toLp _

theorem dilate_ae {r : ℝ} (hr : r≠0) (f : DimFlow.Input E) :
    ∀ᵐ x ∂volume, dilateVector hr f x=(Real.sqrt |r^(Module.finrank ℝ E)|:ℂ)*f (r • x) :=
  (dilation_mem hr f).coeFn_toLp

theorem dilate_norm {r : ℝ} (hr : r≠0) (f : DimFlow.Input E) :
    ‖dilateVector hr f‖=‖f‖ := by
  have he : ‖dilateVector hr f‖^2=|r^(Module.finrank ℝ E)| *
      ∫ x : E, ‖f (r • x)‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [dilate_ae hr f] with x hx
    rw [real_inner_self_eq_norm_sq,hx,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (abs_nonneg _)]
  rw [Measure.integral_comp_smul volume (fun x : E => ‖f x‖^2) r,smul_eq_mul,← mul_assoc,abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.mpr (pow_ne_zero _ hr)),one_mul] at he
  have hh : (∫ x : E, ‖f x‖^2)=‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hh] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def dilate {r : ℝ} (hr : r≠0) : DimFlow.Input E →ₗᵢ[ℂ] DimFlow.Input E where
  toFun := dilateVector hr
  map_add' f g := by
    apply Lp.ext
    have hfg := (Measure.quasiMeasurePreserving_smul volume hr).ae (Lp.coeFn_add f g)
    filter_upwards [dilate_ae hr (f+g),dilate_ae hr f,dilate_ae hr g,hfg,
      Lp.coeFn_add (dilateVector hr f) (dilateVector hr g)] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply,mul_add]
  map_smul' z f := by
    apply Lp.ext
    have hzf := (Measure.quasiMeasurePreserving_smul volume hr).ae (Lp.coeFn_smul z f)
    filter_upwards [dilate_ae hr (z • f),dilate_ae hr f,hzf,
      Lp.coeFn_smul z (dilateVector hr f)] with x h₁ h₂ h₃ h₄
    simp only [h₁,h₂,h₃,h₄,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  norm_map' := dilate_norm hr

end Strichartz.Free.RadialCovariance
