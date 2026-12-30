module

public import Strichartz.RadialLineSeries
import all Strichartz.RadialLineSeries
public import Strichartz.RadialWitnessTimeArc
import all Strichartz.RadialWitnessTimeArc

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Integration of the full physical line Hermite series on a circular
arc. Central-binomial coefficients are kept exactly throughout. -/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine

/-- A total extension used only to write integrals over the disk parameter. -/
def diskAt {a : ℂ} (ha : 0<a.re) (z : ℂ) : LineH :=
  if hz : ‖z‖<1 then disk ha hz else 0

theorem diskAt_eq {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    diskAt ha z=disk ha hz := dif_pos hz

theorem disk_overlap_integral_hasSum {μ : Measure ℝ} [IsFiniteMeasure μ]
    (g : LineH) {a : ℂ} (ha : 0<a.re) {R : ℝ} (hR : 0≤R) (hR1 : R<1)
    {u : ℝ → ℂ} (hu : Continuous u) (hu1 : ∀θ, ‖u θ‖=1) :
    HasSum (fun n : ℕ => ⟪g,mode ha n⟫_ℂ*(factor n:ℂ)*(R:ℂ)^n *
      ∫θ, (u θ)^n ∂μ)
      (∫θ, ⟪g,diskAt ha ((R:ℂ)*u θ)⟫_ℂ ∂μ) := by
  let F : ℕ → ℝ → ℂ := fun n θ => ⟪g,mode ha n⟫_ℂ*(factor n:ℂ)*(R:ℂ)^n*(u θ)^n
  let B : ℕ → ℝ := fun n => ‖g‖*R^n
  have hB : Summable B := (summable_geometric_of_lt_one hR hR1).mul_left ‖g‖
  have ht (θ : ℝ) : HasSum (fun n => F n θ) ⟪g,diskAt ha ((R:ℂ)*u θ)⟫_ℂ := by
    have hz : ‖(R:ℂ)*u θ‖<1 := by
      rw [norm_mul,hu1,mul_one,Complex.norm_real,Real.norm_of_nonneg hR]
      exact hR1
    rw [diskAt_eq ha hz]
    simpa only [F,mul_pow,mul_assoc] using disk_overlap_hasSum g ha hz
  have hs : HasSum (fun n => ∫θ,F n θ ∂μ)
      (∫θ,⟪g,diskAt ha ((R:ℂ)*u θ)⟫_ℂ ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (F:=F) (fun n _ => B n)
      (fun n => (show Continuous (F n) by unfold F; fun_prop).aestronglyMeasurable)
      ?_ (.of_forall fun _ => hB) (integrable_const _) (.of_forall ht)
    intro n
    refine .of_forall fun θ => ?_
    have hc := norm_inner_le_norm (𝕜:=ℂ) g (mode ha n)
    rw [(mode_orthonormal ha).norm_eq_one n,mul_one] at hc
    simp only [F,B,norm_mul,norm_pow,hu1,one_pow,mul_one,Complex.norm_real,
      Real.norm_of_nonneg hR,Real.norm_of_nonneg (factor_nonneg n)]
    calc
      _ ≤ (‖g‖*1)*R^n := mul_le_mul_of_nonneg_right
        (mul_le_mul hc (factor_le_one n) (factor_nonneg n) (norm_nonneg g)) (pow_nonneg hR n)
      _ = _ := by ring
  convert hs using 1
  ext n
  exact (integral_const_mul (⟪g,mode ha n⟫_ℂ*(factor n:ℂ)*(R:ℂ)^n)
    (fun θ => (u θ)^n)).symm

def arcDisk (g : LineH) {a : ℂ} (ha : 0<a.re) (R φ : ℝ) : ℂ :=
  (∫θ in -φ..φ,⟪g,diskAt ha ((R:ℂ)*Complex.exp (-Complex.I*(θ:ℂ)))⟫_ℂ)/(2*π:ℂ)

theorem arcDisk_hasSum (g : LineH) {a : ℂ} (ha : 0<a.re) {R φ : ℝ}
    (hR : 0≤R) (hR1 : R<1) (hφ : 0≤φ) :
    HasSum (fun n : ℕ => ⟪g,mode ha n⟫_ℂ*(factor n:ℂ)*(R:ℂ)^n *
      ArcBounds.arcCoefficient φ n) (arcDisk g ha R φ) := by
  let u : ℝ → ℂ := fun θ => Complex.exp (-Complex.I*(θ:ℂ))
  have hu : Continuous u := by unfold u; fun_prop
  have hu1 (θ : ℝ) : ‖u θ‖=1 := by simp [u,Complex.norm_exp,Complex.mul_re]
  have hs := disk_overlap_integral_hasSum (μ:=volume.restrict (Ioc (-φ) φ)) g ha hR hR1 hu hu1
  have hφ' : -φ≤φ := by linarith
  have hpow (n : ℕ) (θ : ℝ) : (u θ)^n=Complex.exp (-(n:ℂ)*Complex.I*(θ:ℂ)) := by
    dsimp only [u]
    rw [←Complex.exp_natCast_mul]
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

end Strichartz.Free.Stability.SixProbe.RadialLine
