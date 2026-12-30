module

public import Strichartz.SignPlaneModes
import all Strichartz.SignPlaneModes

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exponential tilt has a quadratic remainder in L².  The estimate uses a
single exponential majorant, so pointwise convergence need not be transferred
through a parameter-dependent family of almost-everywhere representatives. -/
noncomputable section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss.Signed

/-- A degree-one and radial degree-two polynomial multiplying the base Gaussian.
The constant term accommodates the center and the normalization. -/
def TangentForm (p e : PlaneH) : Prop :=
  ∃ (α β : ℂ) (L : Plane₂ →L[ℝ] ℂ), ∀ᵐ x ∂volume, e x = p x * (α + L x + β * (↑‖x‖ : ℂ)^2)

private theorem tilt_error {δ t : ℝ} (hδ : 0 < δ) (ht : ‖t‖ ≤ δ) (P z : ℂ) :
    ‖P * Complex.exp (↑t * z) - P - t • (P * z)‖ ≤
      (δ⁻¹ ^ 2 * ‖t ^ 2‖) * (‖P‖ * Real.exp (3 * δ * ‖z‖)) := by
  have h : ‖Complex.exp (↑t * z) - (1 + ↑t * z)‖ ≤
      ‖↑t * z‖ ^ 2 * Real.exp ‖↑t * z‖ := by
    simpa [Finset.sum_range_succ] using Complex.norm_exp_sub_sum_le_norm_mul_exp (↑t * z) 2
  have hz : ‖z‖ ≤ δ⁻¹ * Real.exp (δ * ‖z‖) := by
    rw [le_inv_mul_iff₀ hδ]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  erw [← Complex.coe_smul t (P*z),smul_eq_mul,
    show P * Complex.exp (↑t * z) - P - ↑t * (P * z) =
      P * (Complex.exp (↑t * z) - (1 + ↑t * z)) by ring, norm_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg P)).trans ?_
  rw [norm_mul,Complex.norm_real,mul_pow,norm_pow]
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (norm_nonneg z))
  calc
    _ ≤ ‖P‖ * (‖t‖^2 * (δ⁻¹ * Real.exp (δ * ‖z‖))^2 * Real.exp (δ * ‖z‖)) := by
      gcongr
    _ = _ := by
      rw [show 3 * δ * ‖z‖ = δ * ‖z‖ + δ * ‖z‖ + δ * ‖z‖ by ring,
        Real.exp_add,Real.exp_add]
      ring

/-- Differentiation in L² for a tilt with an L² exponential majorant. -/
theorem tilt_deriv {X : Type} [MeasurableSpace X] {μ : Measure X}
    {p e g : Lp ℂ 2 μ} {r : ℝ → Lp ℂ 2 μ} {Q : X → ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hg : ∀ᵐ x ∂μ, ‖p x‖ * Real.exp (3 * δ * ‖Q x‖) ≤ ‖g x‖)
    (he : ∀ᵐ x ∂μ, e x = p x * Q x)
    (hr : ∀ᶠ t in 𝓝 (0:ℝ), ∀ᵐ x ∂μ, r t x = p x * Complex.exp (↑t * Q x)) :
    r 0 = p ∧ HasDerivAt r e 0 := by
  have h0 : r 0 = p := by
    apply Lp.ext
    filter_upwards [hr.self_of_nhds] with x hx
    simp [hx]
  refine ⟨h0,?_⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (IsBigO.of_bound (δ⁻¹ ^ 2 * ‖g‖) ?_).trans_isLittleO (isLittleO_pow_id one_lt_two)
  filter_upwards [hr,Metric.closedBall_mem_nhds (0:ℝ) hδ] with t hr' ht
  rw [Metric.mem_closedBall,dist_zero_right] at ht
  rw [zero_add,h0,mul_right_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (r t - p) (t • e), Lp.coeFn_sub (r t) p, Lp.coeFn_smul t e,
    hr',he,hg] with x h₁ h₂ h₃ hx he' hg'
  simp only [h₁,Pi.sub_apply,h₂,h₃,Pi.smul_apply,hx,he']
  exact (tilt_error hδ ht (p x) (Q x)).trans
    (mul_le_mul_of_nonneg_left hg' (by positivity))

end Strichartz.Free.Gauss.Signed
