module

public import Strichartz.RadialWitnessArc
import all Strichartz.RadialWitnessArc
public import Strichartz.OscTimePhase
import all Strichartz.OscTimePhase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The full physical Gaussian-disk pairing has exactly its ground
coefficient as its time average, for every admissible complex width. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss.OscTime

theorem disk_physical_mean (g : PlaneH) {p : PlaneH} {r R : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0 < r) (hR : 0≤R) (hR1 : R<1)
    {a : ℂ} (ha : 0<a.re) :
    (∫ t : ℝ, (μ a t:ℂ)*⟪g,disk p r y ((R:ℂ)*ρ a t)⟫_ℂ) =
      ⟪g,radialMode p r y 0⟫_ℂ := by
  let b := fun n : ℕ => ‖g‖*R^n
  let F := fun n : ℕ => fun t : ℝ =>
    (⟪g,radialMode p r y n⟫_ℂ*(R:ℂ)^n)*((μ a t:ℂ)*ρ a t^n)
  have hb : Summable b := (summable_geometric_of_lt_one hR hR1).mul_left ‖g‖
  have ht (t : ℝ) : HasSum (fun n => F n t)
      ((μ a t:ℂ)*⟪g,disk p r y ((R:ℂ)*ρ a t)⟫_ℂ) := by
    have hz : ‖(R:ℂ)*ρ a t‖<1 := by
      rw [norm_mul,ρ_norm ha,mul_one,Complex.norm_real,Real.norm_of_nonneg hR]
      exact hR1
    convert (disk_overlap_hasSum g h hr hz).mul_left (μ a t:ℂ) using 1
    ext n
    simp only [F,mul_pow]
    ring
  have hs : HasSum (fun n => ∫ t, F n t)
      (∫ t, (μ a t:ℂ)*⟪g,disk p r y ((R:ℂ)*ρ a t)⟫_ℂ) := by
    refine hasSum_integral_of_dominated_convergence (F:=F) (fun n t => b n*μ a t)
      (fun n => ((power_integrable ha n).const_mul _).aestronglyMeasurable)
      ?_ (.of_forall fun t => hb.mul_right (μ a t)) ?_ (.of_forall ht)
    · intro n
      refine .of_forall fun t => ?_
      have hc := norm_inner_le_norm (𝕜:=ℂ) g (radialMode p r y n)
      rw [(radialMode_orthonormal h hr).norm_eq_one n,mul_one] at hc
      simp only [F,b,norm_mul,norm_pow,ρ_norm ha,one_pow,mul_one,
        Complex.norm_real,Real.norm_of_nonneg hR,Real.norm_of_nonneg (μ_pos ha t).le]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (pow_nonneg hR n)) (μ_pos ha t).le
    · simpa only [tsum_mul_right] using (μ_integrable ha).const_mul (∑' n, b n)
  have he (n : ℕ) : (∫ t, F n t)=
      if n=0 then ⟪g,radialMode p r y 0⟫_ℂ else 0 := by
    dsimp only [F]
    erw [integral_const_mul,power_mean ha]
    by_cases hn : n=0
    · simp [hn]
    · simp [hn,zero_pow hn]
  simp_rw [he] at hs
  exact hs.tsum_eq.symm.trans (by simp)

theorem disk_physical_mean_zero (g : PlaneH) {p : PlaneH} {r R : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0 < r) (hR : 0≤R) (hR1 : R<1)
    {a : ℂ} (ha : 0<a.re) (h0 : ⟪g,radialMode p r y 0⟫_ℂ=0) :
    (∫ t : ℝ, (μ a t:ℂ)*⟪g,disk p r y ((R:ℂ)*ρ a t)⟫_ℂ)=0 := by
  rw [disk_physical_mean g h hr hR hR1 ha,h0]

end Strichartz.Free.Stability.SixProbe.RadialWitness
