module

public import Strichartz.PolarDefs
import all Strichartz.PolarDefs
public import Strichartz.LensChange
import all Strichartz.LensChange
public import Strichartz.SpaceFields
import all Strichartz.SpaceFields
public import Strichartz.Operator
import all Strichartz.Operator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import all Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import all Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The lens coordinate map without the sharp estimates
These definitions and transfer lemmas are used before taking a maximum.
-/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Space
variable {Θ α β : Type*} [MeasurableSpace Θ] [MeasurableSpace α] [MeasurableSpace β]

def spacetime (τ : Measure Θ) (μ : Measure α) (ν : Measure β) :=
  ENNReal.ofReal gaussDen⁻¹ • τ.prod (μ.prod ν)

end Strichartz.Space
namespace Strichartz.Lens

def normalized : Measure (ℝ × Space) :=
  Strichartz.Space.spacetime angle (volume : Measure Plane) volume

def Reflection (v : ℝ × Space → ℂ) : Prop :=
  ∀ᵐ θ ∂volume.restrict window, ∀ᵐ x ∂volume, ‖v (θ+π,x)‖ = ‖v (θ,-x)‖

theorem den_pos : 0 < Strichartz.Space.gaussDen := by
  unfold Strichartz.Space.gaussDen
  positivity

theorem normalized_finite {F : ℝ × Space → ℝ} :
    Integrable F normalized ↔ Integrable F ((volume.restrict period).prod volume) := by
  have hp : 0 < (2*π)⁻¹ := by positivity
  rw [normalized,Strichartz.Space.spacetime,integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr den_pos)).ne' ENNReal.ofReal_ne_top,
    angle,Measure.prod_smul_left,integrable_smul_measure (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top,← Measure.volume_eq_prod]

variable {u v : ℝ × Space → ℂ}

theorem Reflection.slices (h : Reflection v) :
    ∀ᵐ θ ∂volume.restrict window, slice v (θ+π) = slice v θ := by
  filter_upwards [h] with θ ht
  have he : slice v (θ+π) = ∫ x : Space, density (v (θ,(-1 : ℝ) • x)) := by
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    simp only [density,neg_one_smul,hx]
  rw [he,dilate (fun x => density (v (θ,x))) (show (-1:ℝ) ≠ 0 by norm_num)]
  norm_num [slice]

theorem Reflection.period_integral (h : Reflection v)
    (hi : IntegrableOn (slice v) period) :
    (∫ θ in period, slice v θ) = 2*(∫ θ in window, slice v θ) := by
  have h₀ : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have h₁ : π/2 ≤ π/2+π := by linarith [pi_pos]
  have ha := (intervalIntegrable_iff_integrableOn_Ioc_of_le h₀).mpr
    (hi.mono_set (Ioc_subset_Ioc le_rfl h₁))
  have hb := (intervalIntegrable_iff_integrableOn_Ioc_of_le h₁).mpr
    (hi.mono_set (Ioc_subset_Ioc h₀ le_rfl))
  have hshift := intervalIntegral.integral_comp_add_right (a := -(π/2)) (b := π/2)
    (slice v) π
  rw [show -(π/2)+π = π/2 by ring] at hshift
  unfold period
  rw [← intervalIntegral.integral_of_le (h₀.trans h₁),
    ← intervalIntegral.integral_add_adjacent_intervals ha hb,← hshift,
    intervalIntegral.integral_of_le h₀,intervalIntegral.integral_of_le h₀,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  change _ + (∫ θ in window, slice v (θ+π)) = _
  have he : (∫ θ in window, slice v (θ+π)) = ∫ θ in window, slice v θ :=
    integral_congr_ae h.slices
  rw [he,two_mul]
  rfl

theorem window_finite (hv : Integrable (fun z => density (v z)) normalized) :
    Integrable (fun z => density (v z)) ((volume.restrict window).prod volume) := by
  rw [normalized_finite,Measure.restrict_prod_eq_prod_univ] at hv
  rw [Measure.restrict_prod_eq_prod_univ]
  refine hv.mono_measure (Measure.restrict_mono ?_ le_rfl)
  rintro ⟨θ,x⟩ ⟨⟨ha,hb⟩,h₂⟩
  exact ⟨⟨ha,hb.le.trans (by linarith [pi_pos])⟩,h₂⟩

theorem normalized_integral (hv : Integrable (fun z => density (v z)) normalized) :
    mass normalized v = Strichartz.Space.gaussDen⁻¹ * (2*π)⁻¹ * ∫ θ in period, slice v θ := by
  have hi := normalized_finite.mp hv
  change (∫ z, density (v z) ∂normalized) = _
  rw [normalized,Strichartz.Space.spacetime,angle,Measure.prod_smul_left,
    integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr den_pos).le,ENNReal.toReal_ofReal (by positivity),
    ← Measure.volume_eq_prod,integral_prod _ hi]
  simp only [smul_eq_mul,mul_assoc,slice]

def constant : ℝ := (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ)

theorem constant_pos : 0 < constant := by unfold constant; positivity

variable {u v : ℝ × Space → ℂ}

theorem Identity.transfer (h : Identity u v) (hr : Reflection v)
    (hu : AEStronglyMeasurable (fun z => density (u z)) volume)
    (hv : Integrable (fun z => density (v z)) normalized) :
    Integrable (fun z => density (u z)) ∧
    mass volume u = constant * mass normalized v := by
  have hi := h.finite hu (window_finite hv)
  refine ⟨hi,?_⟩
  have hf := normalized_finite.mp hv
  have he := hr.period_integral hf.integral_prod_left
  rw [normalized_integral hv,he]
  change (∫ z, density (u z)) = _
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  change (∫ t, slice u t) = _
  rw [h.integral]
  unfold constant Strichartz.Space.gaussDen
  have hp : 0 < (3/5:ℝ)^(3/2:ℝ) := by positivity
  have hpi := pi_pos
  field_simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {E U : H → ℝ × Space → ℂ} {K : ℝ}

structure Relates (U E : H → ℝ × Space → ℂ) : Prop where
  measurable : ∀ f, AEStronglyMeasurable (fun z => density (U f z)) volume
  lens : ∀ f, Identity (U f) (E f)
  parity : ∀ f, Reflection (E f)

theorem Relates.mass (h : Relates U E) (L : Evolution normalized E) (f : H) :
    Integrable (fun z => density (U f z)) ∧
    Strichartz.mass volume (U f) = constant * Strichartz.mass normalized (E f) :=
  (h.lens f).transfer (h.parity f) (h.measurable f) (L.finite f)

end Strichartz.Lens

namespace Strichartz.Lens
def radiusSq (x : Space) := x.1.1^2 + x.1.2^2 + x.2^2

def first (u : ℝ × Space → ℂ) (θ : ℝ) (x : Space) : ℂ :=
  Complex.exp (↑((3*θ-radiusSq x*tan θ)/2) * Complex.I) *
    ↑(((cos θ)^(3/2:ℝ))⁻¹) * u (time θ, (cos θ)⁻¹ • x)

def inverse (u : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ := by
  classical
  exact if z.1 ∈ window then first u z.1 z.2 else first u (z.1-π) (-z.2)

theorem first_norm (u : ℝ × Space → ℂ) {θ : ℝ} (ht : θ ∈ window) (x : Space) :
    ‖first u θ x‖ = ((cos θ)^(3/2:ℝ))⁻¹ * ‖u (time θ, (cos θ)⁻¹ • x)‖ := by
  have hc := cos_pos_of_mem_Ioo ht
  rw [first,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem identity_inverse (u : ℝ × Space → ℂ) : Identity u (inverse u) := by
  filter_upwards [ae_restrict_mem measured] with θ ht
  filter_upwards with x
  have hc := cos_pos_of_mem_Ioo ht
  have h : inverse u (θ,cos θ • x) = first u θ (cos θ • x) := if_pos ht
  rw [h,first_norm u ht,inv_smul_smul₀ hc.ne',← mul_assoc,mul_inv_cancel₀ (by positivity),
    one_mul]

theorem reflect_inverse (u : ℝ × Space → ℂ) : Reflection (inverse u) := by
  filter_upwards [ae_restrict_mem measured] with θ ht
  filter_upwards with x
  have hh : θ+π ∉ window := by
    intro h
    linarith only [ht.1,h.2]
  simp [inverse,ht,hh]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H → ℝ × Space → ℂ}

def compactify (U : H → ℝ × Space → ℂ) (f : H) := inverse (U f)

omit [InnerProductSpace ℝ H] [NormedAddCommGroup H] in
theorem relates_compactify (h : ∀ f, AEStronglyMeasurable (fun z => density (U f z)) volume) :
    Relates U (compactify U) :=
  ⟨h,fun f => identity_inverse (U f),fun f => reflect_inverse (U f)⟩

theorem inverse_linear (u v : ℝ × Space → ℂ) (a b : ℝ) (z : ℝ × Space) :
    inverse (fun z => a • u z + b • v z) z = a • inverse u z + b • inverse v z := by
  simp only [inverse,first,Complex.real_smul]
  split <;> ring

theorem inverse_measurable {u : ℝ × Space → ℂ} (h : Measurable u) :
    Measurable (inverse u) := by
  unfold inverse
  refine Measurable.ite (measured.preimage measurable_fst) ?_ ?_
  all_goals unfold first time radiusSq
  all_goals simp only [Real.tan_eq_sin_div_cos]
  all_goals fun_prop

end Strichartz.Lens
