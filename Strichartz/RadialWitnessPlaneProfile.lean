module

public import Strichartz.RadialWitnessArcMoment
import all Strichartz.RadialWitnessArcMoment
public import Strichartz.RadialWitnessPhase
import all Strichartz.RadialWitnessPhase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Explicit physical planar pre-Cauchy witnesses. The profile records
the exact infinite tail norm; bounding it by certificate-friendly
numbers is a separate scalar problem. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness

def planeTestCoeff (A φ k z : ℝ) (n : ℕ) : ℝ :=
  4*A*(1/2)^n*(ArcBounds.arcCoefficient φ n).re+k*√(1-z^2)*z^n

def planeTailCoeff (A φ k z : ℝ) (n : ℕ) : ℝ := planeTestCoeff A φ k z (n+2)

theorem planeTestCoeff_zero (A φ k z : ℝ) :
    planeTestCoeff A φ k z 0=4*A*φ/π+k*√(1-z^2) := by
  rw [planeTestCoeff,ArcBounds.arcCoefficient_zero,Complex.ofReal_re,pow_zero,pow_zero]
  ring

theorem planeTailCoeff_summable (A φ k : ℝ) {z : ℝ} (hz : |z|<1) :
    Summable (planeTailCoeff A φ k z) := by
  have hs : Summable (fun n : ℕ => (1/2:ℝ)^(n+2)) :=
    (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have ha : Summable (fun n : ℕ => (1/2:ℝ)^(n+2)*(ArcBounds.arcCoefficient φ (n+2)).re) := by
    apply Summable.of_norm_bounded (hs.mul_right (1/π))
    intro n
    have hb : |(ArcBounds.arcCoefficient φ (n+2)).re|≤1/π := by
      apply (Complex.abs_re_le_norm _).trans
      apply (ArcBounds.arcCoefficient_bound φ (by omega : 0<n+2)).trans
      apply one_div_le_one_div_of_le pi_pos
      have hn : (1:ℝ)≤(n+2:ℕ) := by exact_mod_cast (by omega : 1≤n+2)
      nlinarith [pi_pos]
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(1/2:ℝ)^(n+2))]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hz' : Summable (fun n : ℕ => z^(n+2)) :=
    (summable_nat_add_iff 2).mpr (summable_geometric_of_abs_lt_one hz)
  convert (ha.mul_left (4*A)).add (hz'.mul_left (k*√(1-z^2))) using 1
  ext n
  unfold planeTailCoeff planeTestCoeff
  ring

theorem real_square_summable {f : ℕ → ℝ} (hf : Summable f) : Summable (fun n => f n^2) := by
  have hp := hf.norm.mul_norm hf.norm
  have hi : Function.Injective (fun n : ℕ => (n,n)) := fun i j h => congrArg Prod.fst h
  have hh := hp.comp_injective hi
  change Summable (fun n : ℕ => ‖f n*f n‖) at hh
  have he (n : ℕ) : ‖f n*f n‖=f n^2 := by
    rw [←sq,Real.norm_of_nonneg (sq_nonneg (f n))]
  simpa only [he] using hh

def planeProfile (A φ k z β : ℝ) (hA : 0≤A) (hφ : 0≤φ) (hk : 0≤k) (hβ : 0<β) : ArcBounds.Profile where
  C := 4*A*φ/π+k*√(1-z^2)
  N := √(∑' n : ℕ,planeTailCoeff A φ k z n^2)
  b := β
  C_nonneg := by positivity
  N_nonneg := sqrt_nonneg _
  b_pos := hβ

theorem arcDisk_real_hasSum (g : PlaneH) {p : PlaneH} {r R φ : ℝ} {y : Plane₂}
    (hc : centered p r y) (hr : 0<r) (hR : 0≤R) (hR1 : R<1) (hφ : 0≤φ) :
    HasSum (fun n : ℕ => (⟪g,radialMode p r y n⟫_ℂ).re*R^n*(ArcBounds.arcCoefficient φ n).re)
      (arcDisk g p r y R φ).re := by
  have hs := (arcDisk_hasSum g hc hr hR hR1 hφ).mapL Complex.reCLM
  simp only [Complex.reCLM_apply] at hs
  convert hs using 1
  ext n
  simp only [Complex.mul_re,Complex.mul_im,←Complex.ofReal_pow,
    Complex.ofReal_re,Complex.ofReal_im,ArcBounds.arcCoefficient_real,mul_zero,
    zero_mul,sub_zero,add_zero]

theorem planeTestCoeff_hasSum (g : PlaneH) {p : PlaneH} {r φ z : ℝ} {y : Plane₂}
    (hc : centered p r y) (hr : 0<r) (hφ : 0≤φ) (hz : |z|<1) (A k : ℝ) :
    HasSum (fun n : ℕ => planeTestCoeff A φ k z n*(⟪g,radialMode p r y n⟫_ℂ).re)
      (4*A*(arcDisk g p r y (1/2) φ).re+
        k*√(1-z^2)*(⟪g,disk p r y (z:ℂ)⟫_ℂ).re) := by
  have hs := (arcDisk_real_hasSum g hc hr (by norm_num : (0:ℝ)≤1/2) (by norm_num) hφ).mul_left (4*A)
  have ht := (disk_overlap_real_hasSum g hc hr hz).mul_left (k*√(1-z^2))
  refine (hs.add ht).congr_fun fun n => ?_
  unfold planeTestCoeff
  ring

end Strichartz.Free.Stability.SixProbe.RadialWitness
