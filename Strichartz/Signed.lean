module

public import Mathlib.Analysis.Complex.Basic
import all Mathlib.Analysis.Complex.Basic
public import Strichartz.Projection
import all Strichartz.Projection
public import Strichartz.Mixed
import all Strichartz.Mixed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
import all Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
import all Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity
public import Strichartz.Certificates
import all Strichartz.Certificates

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The signed test in dimension three

The measure can include the normalization of the spacetime integral.
The argument is uniform in the signed-test coefficients. The two norm
powers are the actual real exponents. We avoid division on the zero set.
-/
noncomputable section
open MeasureTheory
namespace Strichartz

structure SupportingLine (a β C σ : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  β_nonneg : 0 ≤ β
  slope_nonneg : 0 ≤ σ
  tangent : ∀ s : ℝ, 0 ≤ s →
    C + σ*(s^3-1) ≤ s^4 - 2*a*s^7 + (a^2+β)*s^10

theorem Schmidt.support :
    SupportingLine (3/20) (81/2000) (Schmidt.T 1) Schmidt.slope := by
  refine ⟨by norm_num, by norm_num, Schmidt.constants.2.2.le, ?_⟩
  intro s hs
  have h := Schmidt.tangent hs
  unfold Schmidt.T at *
  linarith only [h]

namespace SupportingLine

variable {a β C σ : ℝ}

theorem homogeneous (h : SupportingLine a β C σ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (C-σ)*u^10 + σ*u^4*(u^3*v^3) ≤
    v^4*(u^3-a*v^3)^2 + β*v^10 := by
  rcases hu.eq_or_lt with he|hp
  · rw [← he]
    have hb := h.β_nonneg
    norm_num
    positivity
  have ht := h.tangent (v/u) (div_nonneg hv hp.le)
  field_simp at ht
  linarith only [ht]

private theorem root_powers {u : ℝ} (hu : 0 ≤ u) :
    ∃ r : ℝ, 0 ≤ r ∧ r^3 = u ∧ r^4 = u^(4/3 : ℝ) ∧ r^10 = u^(10/3 : ℝ) := by
  refine ⟨u ^ ((3:ℝ)⁻¹), Real.rpow_nonneg hu _, ?_, ?_, ?_⟩
  · simpa using Real.rpow_inv_natCast_pow (n := 3) hu (by decide)
  · rw [← Real.rpow_mul_natCast hu]; norm_num
  · rw [← Real.rpow_mul_natCast hu]; norm_num

private theorem scale_norm {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : ‖r • z‖ = r*‖z‖ := by
  rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]

theorem pointwise (h : SupportingLine a β C σ) (f g : ℂ) :
    (C-σ)*‖f‖^(10/3 : ℝ) + σ*(‖f‖^(4/3 : ℝ)*(star f * g).re) ≤
    ‖g‖^(4/3 : ℝ)*‖f-a • g‖^2 + β*‖g‖^(10/3 : ℝ) := by
  obtain ⟨u, hu, hu3, hu4, hu10⟩ := root_powers (norm_nonneg f)
  obtain ⟨v, hv, hv3, hv4, hv10⟩ := root_powers (norm_nonneg g)
  have hc := Complex.re_le_norm (star f * g)
  rw [norm_mul, norm_star, ← hu3, ← hv3] at hc
  have hd : (u^3-a*v^3)^2 ≤ ‖f-a • g‖^2 := by
    rw [hu3, hv3, sq_le_sq, abs_of_nonneg (norm_nonneg _)]
    simpa only [scale_norm h.a_nonneg]
      using abs_norm_sub_norm_le f (a • g)
  rw [← hu10, ← hu4, ← hv4, ← hv10]
  linarith only [h.homogeneous hu hv,
    mul_le_mul_of_nonneg_left hc (mul_nonneg h.slope_nonneg (pow_nonneg hu 4)),
    mul_le_mul_of_nonneg_left hd (pow_nonneg hv 4)]

/-- In the paper W = c², y = W^(1/3). -/
theorem scaled (h : SupportingLine a β C σ) (f v : ℂ) {c y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y) (he : y^3 = c^2) :
    (y*(C-σ))*‖f‖^(10/3 : ℝ) +
      (y*σ)*(‖f‖^(4/3 : ℝ)*(star f * (c • v)).re) ≤
    ‖v‖^(4/3 : ℝ)*‖c • f-(a*c^2) • v‖^2 + (β*(c^2)^2)*‖v‖^(10/3 : ℝ) := by
  have hy2 : c^(4/3 : ℝ) = y^2 := by
    rw [show (4/3:ℝ) = ↑(2:ℕ) * (↑(3:ℕ))⁻¹ * ↑(2:ℕ) by norm_num,
      Real.rpow_mul_natCast hc, Real.rpow_natCast_mul hc, ← he,
      Real.pow_rpow_inv_natCast hy (by decide)]
  have hy5 : c^(10/3 : ℝ) = y^5 := by
    rw [show (10/3:ℝ) = ↑(2:ℕ) * (↑(3:ℕ))⁻¹ * ↑(5:ℕ) by norm_num,
      Real.rpow_mul_natCast hc, Real.rpow_natCast_mul hc, ← he,
      Real.pow_rpow_inv_natCast hy (by decide)]
  have ht := mul_le_mul_of_nonneg_left (h.pointwise f (c • v)) hy
  rw [scale_norm hc, Real.mul_rpow hc (norm_nonneg v),
      Real.mul_rpow hc (norm_nonneg v), hy2, hy5] at ht
  have id : c • f - (a*c^2) • v = c • (f - a • (c • v)) := by
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [id, scale_norm hc, mul_pow, ← he]
  linarith only [ht]

end SupportingLine

theorem Projection.support : SupportingLine Projection.A Projection.β Projection.C Projection.slope :=
  ⟨by norm_num [Projection.A], by norm_num [Projection.β], Projection.slope_pos.le, Projection.tangent⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f v : Ω → ℂ} {K c y a β C σ : ℝ}

def mass (μ : Measure Ω) (v : Ω → ℂ) := ∫ x, ‖v x‖^(10/3 : ℝ) ∂μ

def square (μ : Measure Ω) (f v : Ω → ℂ) (c a : ℝ) :=
  ∫ x, ‖v x‖^(4/3 : ℝ)*‖c • f x - (a*c^2) • v x‖^2 ∂μ

/-- Extremality along a real perturbation with inner product one
and squared norm c². The spacetime measure absorbs the factor 1/J. -/
structure Variation (μ : Measure Ω) (f v : Ω → ℂ) (K c : ℝ) : Prop where
  hp : ∀ r : ℝ, Integrable (fun x => ‖f x + r • (c • v x)‖ ^ (10/3 : ℝ)) μ
  hv : Integrable (fun x => ‖v x‖ ^ (10/3 : ℝ)) μ
  value : mass μ f = K
  maximal : ∀ r : ℝ, (∫ x, ‖f x + r • (c • v x)‖ ^ (10/3 : ℝ) ∂μ) ≤
    K * (1 + 2*r + r^2*c^2) ^ (5/3 : ℝ)

/-- The signed integral inequality, including the contribution of {f = 0}. -/
theorem SupportingLine.signed_test (h : SupportingLine a β C σ) (p : Variation μ f v K c)
    (hc : 0 ≤ c) (hy : 0 ≤ y) (he : y^3 = c^2) :
    K*y*C ≤ square μ f v c a + β*(c^2)^2 * mass μ v := by
  have hsq := mixed_scaled_integrable (a := a) (f := f) (c := c) p.hv p.hp
  have hf : Integrable (fun x => ‖f x‖ ^ (10/3:ℝ)) μ := by simpa using p.hp 0
  have hlin := euler_integrable (f := f) (g := fun x => c • v x) p.hp
  have hm := p.value
  unfold mass at hm
  have hu := euler_test (f := f) (g := fun x => c • v x) p.hp hlin hm p.maximal
  have ha := hf.const_mul (y*(C-σ))
  have hb := hlin.const_mul (y*σ)
  have hd := p.hv.const_mul (β*(c^2)^2)
  have hi := integral_mono (ha.add hb) (hsq.add hd) (fun x => h.scaled (f x) (v x) hc hy he)
  simp only [Pi.add_apply] at hi
  rw [integral_add ha hb, integral_add hsq hd] at hi
  simp only [integral_const_mul, hm, hu] at hi
  unfold square mass
  linarith only [hi]

end Strichartz
