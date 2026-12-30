module

public import Strichartz.RadialWitnessSeries
import all Strichartz.RadialWitnessSeries
public import Strichartz.RadialNextArcCoefficient
import all Strichartz.RadialNextArcCoefficient

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Integrating the genuine planar radial series on a time arc

Absolute geometric domination justifies the exchange of the full physical
Laguerre series and the arc integral. Every Fourier coefficient is exact. -/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness

theorem disk_overlap_integral_hasSum {μ : Measure ℝ} [IsFiniteMeasure μ]
    (g : PlaneH) {p : PlaneH} {r R : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) (hR : 0≤R) (hR1 : R<1)
    {u : ℝ → ℂ} (hu : Continuous u) (hu1 : ∀ θ, ‖u θ‖=1) :
    HasSum (fun n : ℕ => ⟪g,radialMode p r y n⟫_ℂ*(R:ℂ)^n * ∫ θ, (u θ)^n ∂μ)
      (∫ θ, ⟪g,disk p r y ((R:ℂ)*u θ)⟫_ℂ ∂μ) := by
  let F : ℕ → ℝ → ℂ := fun n θ => ⟪g,radialMode p r y n⟫_ℂ*(R:ℂ)^n*(u θ)^n
  let B : ℕ → ℝ := fun n => ‖g‖*R^n
  have hB : Summable B := (summable_geometric_of_lt_one hR hR1).mul_left ‖g‖
  have ht (θ : ℝ) : HasSum (fun n => F n θ)
      ⟪g,disk p r y ((R:ℂ)*u θ)⟫_ℂ := by
    have hz : ‖(R:ℂ)*u θ‖<1 := by
      rw [norm_mul,hu1,mul_one,Complex.norm_real,Real.norm_of_nonneg hR]
      exact hR1
    simpa only [F,mul_pow,mul_assoc] using disk_overlap_hasSum g h hr hz
  have hs : HasSum (fun n => ∫ θ, F n θ ∂μ)
      (∫ θ, ⟪g,disk p r y ((R:ℂ)*u θ)⟫_ℂ ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (F := F) (fun n _ => B n)
      (fun n => (show Continuous (F n) by unfold F; fun_prop).aestronglyMeasurable)
      ?_ (.of_forall fun _ => hB) (integrable_const _) (.of_forall ht)
    intro n
    refine .of_forall fun θ => ?_
    have hc := norm_inner_le_norm (𝕜 := ℂ) g (radialMode p r y n)
    rw [(radialMode_orthonormal h hr).norm_eq_one n,mul_one] at hc
    simp only [F,B,norm_mul,norm_pow,hu1,one_pow,mul_one,Complex.norm_real,
      Real.norm_of_nonneg hR]
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg hR n)
  convert hs using 1
  ext n
  exact (integral_const_mul (⟪g,radialMode p r y n⟫_ℂ*(R:ℂ)^n)
    (fun θ => (u θ)^n)).symm

def arcDisk (g p : PlaneH) (r : ℝ) (y : Plane₂) (R φ : ℝ) : ℂ :=
  (∫ θ in -φ..φ, ⟪g,disk p r y ((R:ℂ)*Complex.exp (-Complex.I*(θ:ℂ)))⟫_ℂ) /
    (2*π:ℂ)

theorem arcDisk_hasSum (g : PlaneH) {p : PlaneH} {r R φ : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) (hR : 0≤R) (hR1 : R<1) (hφ : 0≤φ) :
    HasSum (fun n : ℕ => ⟪g,radialMode p r y n⟫_ℂ*(R:ℂ)^n *
      ArcBounds.arcCoefficient φ n) (arcDisk g p r y R φ) := by
  let u : ℝ → ℂ := fun θ => Complex.exp (-Complex.I*(θ:ℂ))
  have hu : Continuous u := by unfold u; fun_prop
  have hu1 (θ : ℝ) : ‖u θ‖=1 := by
    simp [u,Complex.norm_exp,Complex.mul_re]
  have hs := disk_overlap_integral_hasSum (μ := volume.restrict (Ioc (-φ) φ))
    g h hr hR hR1 hu hu1
  have hφ' : -φ≤φ := by linarith
  have hpow (n : ℕ) (θ : ℝ) : (u θ)^n = Complex.exp (-(n:ℂ)*Complex.I*(θ:ℂ)) := by
    dsimp only [u]
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  simp only [hpow] at hs
  have hs' := hs.div_const (2*π:ℂ)
  convert hs' using 1
  · ext n
    rw [ArcBounds.arcCoefficient,intervalIntegral.integral_of_le hφ']
    push_cast
    ring
  · rw [arcDisk,intervalIntegral.integral_of_le hφ']

end Strichartz.Free.Stability.SixProbe.RadialWitness
