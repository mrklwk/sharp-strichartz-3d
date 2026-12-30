module

public import Strichartz.RadialLineArcMoment
import all Strichartz.RadialLineArcMoment
public import Strichartz.RadialLineTail
import all Strichartz.RadialLineTail
public import Strichartz.RadialLineNormalized
import all Strichartz.RadialLineNormalized
public import Strichartz.RadialWitnessPlaneProfile
import all Strichartz.RadialWitnessPlaneProfile

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The line profile with its exact infinite even-Hermite coefficient norm.
Only scalar enclosures of this norm remain for endpoint certificates. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock

def lineTestCoeff (A c₃ c₄ φ k z : ℝ) (n : ℕ) : ℝ :=
  A*((6*c₃+10*c₄)*(if n=0 then 1 else 0)-
    factor n*(6*c₃*(2/3)^n+10*c₄*(2/5)^n)*(ArcBounds.arcCoefficient φ n).re)+
    k*√(√(1-z^2))*factor n*z^n

def lineTailCoeff (A c₃ c₄ φ k z : ℝ) (n : ℕ) : ℝ := lineTestCoeff A c₃ c₄ φ k z (n+2)

theorem lineTestCoeff_zero (A c₃ c₄ φ k z : ℝ) :
    lineTestCoeff A c₃ c₄ φ k z 0=
      A*(6*c₃+10*c₄)*(1-φ/π)+k*√(√(1-z^2)) := by
  simp only [lineTestCoeff,factor,Nat.mul_zero,Nat.factorial_zero,Nat.cast_one,Real.sqrt_one,
    pow_zero,mul_one,div_one,ite_true,ArcBounds.arcCoefficient_zero,Complex.ofReal_re]
  ring

theorem arcCoeff_tail_summable {R : ℝ} (hR : 0≤R) (hR1 : R<1) (φ : ℝ) :
    Summable (fun n : ℕ => R^(n+2)*(ArcBounds.arcCoefficient φ (n+2)).re) := by
  have hs : Summable (fun n : ℕ => R^(n+2)) :=
    (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one hR hR1)
  apply Summable.of_norm_bounded (hs.mul_right (1/π))
  intro n
  have hb : |(ArcBounds.arcCoefficient φ (n+2)).re|≤1/π := by
    apply (Complex.abs_re_le_norm _).trans
    apply (ArcBounds.arcCoefficient_bound φ (by omega : 0<n+2)).trans
    apply one_div_le_one_div_of_le pi_pos
    have hn : (1:ℝ)≤(n+2:ℕ) := by exact_mod_cast (by omega : 1≤n+2)
    nlinarith [pi_pos]
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hR _)]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg hR _)

theorem lineTailCoeff_summable (A c₃ c₄ φ k : ℝ) {z : ℝ} (hz : |z|<1) :
    Summable (lineTailCoeff A c₃ c₄ φ k z) := by
  have h₆ := (arcCoeff_tail_summable (by norm_num : (0:ℝ)≤2/3) (by norm_num) φ).mul_left (6*c₃)
  have h₁₀ := (arcCoeff_tail_summable (by norm_num : (0:ℝ)≤2/5) (by norm_num) φ).mul_left (10*c₄)
  have hz' : Summable (fun n : ℕ => z^(n+2)) :=
    (summable_nat_add_iff 2).mpr (summable_geometric_of_abs_lt_one hz)
  let f : ℕ → ℝ := fun n => -A*(6*c₃*((2/3)^(n+2)*(ArcBounds.arcCoefficient φ (n+2)).re)+
    10*c₄*((2/5)^(n+2)*(ArcBounds.arcCoefficient φ (n+2)).re))+
    k*√(√(1-z^2))*z^(n+2)
  have hf : Summable f := ((h₆.add h₁₀).mul_left (-A)).add (hz'.mul_left _)
  apply Summable.of_norm_bounded hf.norm
  intro n
  have he : lineTailCoeff A c₃ c₄ φ k z n=factor (n+2)*f n := by
    simp only [lineTailCoeff,lineTestCoeff,show n+2≠0 by omega,if_false,mul_zero,zero_sub,f]
    ring
  rw [he,norm_mul,Real.norm_of_nonneg (factor_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_le_one _)

def lineProfile (A c₃ c₄ φ k z β : ℝ) (hA : 0≤A) (hc₃ : 0≤c₃) (hc₄ : 0≤c₄)
    (hφ : φ≤π) (hk : 0≤k) (hβ : 0<β) : ArcBounds.Profile where
  C := A*(6*c₃+10*c₄)*(1-φ/π)+k*√(√(1-z^2))
  N := √(∑' n : ℕ,lineTailCoeff A c₃ c₄ φ k z n^2)
  b := β
  C_nonneg := by
    have hh : 0≤1-φ/π := sub_nonneg.mpr ((div_le_one pi_pos).mpr hφ)
    positivity
  N_nonneg := sqrt_nonneg _
  b_pos := hβ

theorem arcDisk_real_hasSum (g : LineH) {a : ℂ} (ha : 0<a.re) {R φ : ℝ}
    (hR : 0≤R) (hR1 : R<1) (hφ : 0≤φ) :
    HasSum (fun n : ℕ => (⟪g,mode ha n⟫_ℂ).re*factor n*R^n*(ArcBounds.arcCoefficient φ n).re)
      (arcDisk g ha R φ).re := by
  have hs := (arcDisk_hasSum g ha hR hR1 hφ).mapL Complex.reCLM
  simp only [Complex.reCLM_apply] at hs
  convert hs using 1
  ext n
  simp only [Complex.mul_re,Complex.mul_im,←Complex.ofReal_pow,
    Complex.ofReal_re,Complex.ofReal_im,ArcBounds.arcCoefficient_real,mul_zero,
    zero_mul,sub_zero,add_zero]

theorem disk_overlap_real_hasSum (g : LineH) {a : ℂ} (ha : 0<a.re) {z : ℝ} (hz : |z|<1) :
    HasSum (fun n : ℕ => (⟪g,mode ha n⟫_ℂ).re*factor n*z^n)
      (⟪g,disk ha (by simpa using hz : ‖(z:ℂ)‖<1)⟫_ℂ).re := by
  have hs := (disk_overlap_hasSum g ha (by simpa using hz : ‖(z:ℂ)‖<1)).mapL Complex.reCLM
  simp only [Complex.reCLM_apply] at hs
  convert hs using 1
  ext n
  simp only [Complex.mul_re,Complex.mul_im,←Complex.ofReal_pow,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]

theorem lineTestCoeff_hasSum (g : LineH) {a : ℂ} (ha : 0<a.re) {φ z : ℝ}
    (hφ : 0≤φ) (hz : |z|<1) (A c₃ c₄ k : ℝ) :
    HasSum (fun n : ℕ => lineTestCoeff A c₃ c₄ φ k z n*(⟪g,mode ha n⟫_ℂ).re)
      (A*(6*c₃*(⟪g,unitPacket ha 0⟫_ℂ-arcDisk g ha (2/3) φ).re+
        10*c₄*(⟪g,unitPacket ha 0⟫_ℂ-arcDisk g ha (2/5) φ).re)+
        k*√(√(1-z^2))*(⟪g,disk ha (by simpa using hz : ‖(z:ℂ)‖<1)⟫_ℂ).re) := by
  have hg : HasSum (fun n : ℕ => (if n=0 then 1 else 0)*(⟪g,mode ha n⟫_ℂ).re)
      (⟪g,unitPacket ha 0⟫_ℂ).re := by
    convert hasSum_ite_eq 0 (⟪g,unitPacket ha 0⟫_ℂ).re using 1
    ext n
    split_ifs with hn
    · subst n
      simp [mode_zero]
    · simp
  have h₆ := (hg.sub (arcDisk_real_hasSum g ha (by norm_num : (0:ℝ)≤2/3) (by norm_num) hφ)).mul_left (6*c₃)
  have h₁₀ := (hg.sub (arcDisk_real_hasSum g ha (by norm_num : (0:ℝ)≤2/5) (by norm_num) hφ)).mul_left (10*c₄)
  have ht := (disk_overlap_real_hasSum g ha hz).mul_left (k*√(√(1-z^2)))
  have hs := ((h₆.add h₁₀).mul_left A).add ht
  simp only [←Complex.sub_re] at hs
  refine hs.congr_fun fun n => ?_
  unfold lineTestCoeff
  ring

end Strichartz.Free.Stability.SixProbe.RadialLine
