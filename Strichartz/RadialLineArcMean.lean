module

public import Strichartz.RadialLineFlowMoment
import all Strichartz.RadialLineFlowMoment
public import Strichartz.RadialLineTimeArc
import all Strichartz.RadialLineTimeArc
public import Strichartz.RadialWitnessArcMoment
import all Strichartz.RadialWitnessArcMoment

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Full and complementary physical time-arc means of the actual line
disk. Absolute geometric domination controls the entire Hermite series. -/
noncomputable section
open MeasureTheory Real Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Gauss.Line.Fock.Basis Gauss.OscTime RadialWitness

variable {a : ℂ} (ha : 0<a.re)

theorem circle_term_bound (g : LineH) {R : ℝ} (hR : 0≤R)
    {u : ℝ → ℂ} (hu1 : ∀t,‖u t‖=1) (n : ℕ) (t : ℝ) :
    ‖⟪g,mode ha n⟫_ℂ*(factor n:ℂ)*(R:ℂ)^n*(u t)^n‖≤‖g‖*R^n := by
  have hc := norm_inner_le_norm (𝕜:=ℂ) g (mode ha n)
  rw [(mode_orthonormal ha).norm_eq_one n,mul_one] at hc
  simp only [norm_mul,norm_pow,hu1,one_pow,mul_one,Complex.norm_real,
    Real.norm_of_nonneg hR,Real.norm_of_nonneg (factor_nonneg n)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul hc (factor_le_one n) (factor_nonneg n) (norm_nonneg g)) (pow_nonneg hR n)

theorem circle_overlap_continuous (g : LineH) {R : ℝ} (hR : 0≤R) (hR1 : R<1)
    {u : ℝ → ℂ} (hu : Continuous u) (hu1 : ∀t,‖u t‖=1) :
    Continuous (fun t => ⟪g,diskAt ha ((R:ℂ)*u t)⟫_ℂ) := by
  let F : ℕ → ℝ → ℂ := fun n t => ⟪g,mode ha n⟫_ℂ*(factor n:ℂ)*(R:ℂ)^n*(u t)^n
  have hc := continuous_tsum (f:=F) (fun n => by unfold F; fun_prop)
    ((summable_geometric_of_lt_one hR hR1).mul_left ‖g‖) (circle_term_bound ha g hR hu1)
  convert hc using 1
  ext t
  have hz : ‖(R:ℂ)*u t‖<1 := by
    rw [norm_mul,hu1,mul_one,Complex.norm_real,Real.norm_of_nonneg hR]
    exact hR1
  rw [diskAt_eq ha hz]
  have hs := disk_overlap_hasSum g ha hz
  simpa only [F,mul_pow,mul_assoc] using hs.tsum_eq.symm

theorem weighted_pairing_integrable (g : LineH) {R : ℝ} (hR : 0≤R) (hR1 : R<1)
    {u : ℝ → ℂ} (hu : Continuous u) (hu1 : ∀t,‖u t‖=1) :
    Integrable (fun t : ℝ => (μ a t:ℂ)*⟪g,diskAt ha ((R:ℂ)*u t)⟫_ℂ) := by
  have hR' : ‖(R:ℂ)‖<1 := by simpa only [Complex.norm_real,Real.norm_of_nonneg hR] using hR1
  let B := ‖disk ha hR'‖
  have hc := circle_overlap_continuous ha g hR hR1 hu hu1
  apply ((μ_integrable ha).mul_const (‖g‖*B)).mono'
    ((Complex.continuous_ofReal.comp (μ_cont ha)).mul hc).aestronglyMeasurable
  refine .of_forall fun t => ?_
  have hz : ‖(R:ℂ)*u t‖<1 := by
    rw [norm_mul,hu1,mul_one,Complex.norm_real,Real.norm_of_nonneg hR]
    exact hR1
  have hs := disk_norm_sq ha hz
  have ht := disk_norm_sq ha hR'
  rw [norm_mul,hu1,mul_one] at hs
  have he : ‖disk ha hz‖=B := by dsimp only [B]; nlinarith [norm_nonneg (disk ha hz),norm_nonneg (disk ha hR')]
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [diskAt_eq ha hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg (μ_pos ha t).le]
  exact mul_le_mul_of_nonneg_left (by simpa only [he] using norm_inner_le_norm (𝕜:=ℂ) g (disk ha hz))
    (μ_pos ha t).le

theorem backward_pairing_mean (g : LineH) {R : ℝ} (hR : 0≤R) (hR1 : R<1) :
    (∫t : ℝ,(μ a t:ℂ)*⟪g,diskAt ha ((R:ℂ)*conj (ρ a t))⟫_ℂ)=⟪g,unitPacket ha 0⟫_ℂ := by
  let F : ℕ → ℝ → ℂ := fun n t => (μ a t:ℂ)*
    (⟪g,mode ha n⟫_ℂ*(factor n:ℂ)*(R:ℂ)^n*conj (ρ a t)^n)
  let B : ℕ → ℝ := fun n => ‖g‖*R^n
  have hB : Summable B := (summable_geometric_of_lt_one hR hR1).mul_left ‖g‖
  have hu (t : ℝ) : ‖conj (ρ a t)‖=1 := by rw [Complex.norm_conj,ρ_norm ha]
  have hs : HasSum (fun n : ℕ => ∫t : ℝ,F n t)
      (∫t : ℝ,(μ a t:ℂ)*⟪g,diskAt ha ((R:ℂ)*conj (ρ a t))⟫_ℂ) := by
    refine hasSum_integral_of_dominated_convergence (F:=F) (fun n t => μ a t*B n)
      (fun n => (show Continuous (F n) by have hμ := μ_cont ha; have hρ := ρ_cont ha; unfold F; fun_prop).aestronglyMeasurable)
      ?_ (.of_forall fun t => hB.mul_left (μ a t)) ?_ ?_
    · intro n
      refine .of_forall fun t => ?_
      dsimp only [F]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (μ_pos ha t).le]
      exact mul_le_mul_of_nonneg_left (circle_term_bound ha g hR hu n t) (μ_pos ha t).le
    · simp_rw [tsum_mul_left]
      exact (μ_integrable ha).mul_const _
    · refine .of_forall fun t => ?_
      have hz : ‖(R:ℂ)*conj (ρ a t)‖<1 := by
        rw [norm_mul,hu,mul_one,Complex.norm_real,Real.norm_of_nonneg hR]
        exact hR1
      rw [diskAt_eq ha hz]
      simpa only [F,mul_pow,mul_assoc] using (disk_overlap_hasSum g ha hz).mul_left (μ a t:ℂ)
  have hi (n : ℕ) : (∫t : ℝ,F n t)=
      if n=0 then ⟪g,unitPacket ha 0⟫_ℂ else 0 := by
    have hm := Gauss.OscTime.moment ha 0 n
    simp only [pow_zero,one_mul,eq_comm (a:=0)] at hm
    have he : (fun t : ℝ => F n t)=fun t =>
        (⟪g,mode ha n⟫_ℂ*(factor n:ℂ)*(R:ℂ)^n)*((μ a t:ℂ)*conj (ρ a t)^n) := by
      ext t
      unfold F
      ring
    rw [he]
    erw [integral_const_mul (L:=ℂ),hm]
    by_cases hn : n=0
    · subst n
      simp [mode,factor,head]
    · simp [hn]
  simp only [hi] at hs
  exact hs.unique (hasSum_ite_eq 0 ⟪g,unitPacket ha 0⟫_ℂ)

end Strichartz.Free.Stability.SixProbe.RadialLine
