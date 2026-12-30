module

public import Strichartz.GroundTimeMean29
import all Strichartz.GroundTimeMean29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss.OscTime

theorem disk_physical_integrable (g : PlaneH) {p : PlaneH} {r R : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0 < r) (hR : 0≤R) (hR1 : R<1)
    {a : ℂ} (ha : 0<a.re) :
    Integrable (fun t : ℝ => (μ a t:ℂ)*⟪g,disk p r y ((R:ℂ)*ρ a t)⟫_ℂ) := by
  let F := fun n : ℕ => fun t : ℝ =>
    (⟪g,radialMode p r y n⟫_ℂ*(R:ℂ)^n)*((μ a t:ℂ)*ρ a t^n)
  have hz (t : ℝ) : ‖(R:ℂ)*ρ a t‖=R := by
    rw [norm_mul,ρ_norm ha,mul_one,Complex.norm_real,Real.norm_of_nonneg hR]
  have ht (t : ℝ) : HasSum (fun n => F n t)
      ((μ a t:ℂ)*⟪g,disk p r y ((R:ℂ)*ρ a t)⟫_ℂ) := by
    have hh := disk_overlap_hasSum g h hr (z:=(R:ℂ)*ρ a t) (by rw [hz]; exact hR1)
    convert hh.mul_left (μ a t:ℂ) using 1
    ext n
    simp only [F,mul_pow]
    ring
  have hm := aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun N : ℕ => (Finset.range N).aestronglyMeasurable_fun_sum
      (fun n _ => ((power_integrable ha n).const_mul
        (⟪g,radialMode p r y n⟫_ℂ*(R:ℂ)^n)).aestronglyMeasurable))
    (.of_forall fun t => (ht t).tendsto_sum_nat)
  apply ((μ_integrable ha).mul_const (‖g‖*√((1-R^2)⁻¹))).mono' hm
  refine .of_forall fun t => ?_
  have hn := disk_norm_sq h hr (z:=(R:ℂ)*ρ a t) (by rw [hz]; exact hR1)
  rw [hz] at hn
  have hn' : ‖disk p r y ((R:ℂ)*ρ a t)‖=√((1-R^2)⁻¹) := by
    rw [←hn,Real.sqrt_sq (norm_nonneg _)]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (μ_pos ha t).le]
  exact mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm (𝕜:=ℂ) g _).trans_eq (by rw [hn'])) (μ_pos ha t).le

theorem disk_physical_real_mean_zero (g : PlaneH) {p : PlaneH} {r R : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0 < r) (hR : 0≤R) (hR1 : R<1)
    {a : ℂ} (ha : 0<a.re) (h0 : ⟪g,radialMode p r y 0⟫_ℂ=0) :
    (∫ t : ℝ, μ a t*(⟪g,disk p r y ((R:ℂ)*ρ a t)⟫_ℂ).re)=0 := by
  have hi := integral_re (disk_physical_integrable g h hr hR hR1 ha)
  change (∫ t : ℝ, ((μ a t:ℂ)*⟪g,disk p r y ((R:ℂ)*ρ a t)⟫_ℂ).re)=
    (∫ t : ℝ, (μ a t:ℂ)*⟪g,disk p r y ((R:ℂ)*ρ a t)⟫_ℂ).re at hi
  simpa only [Complex.re_ofReal_mul,disk_physical_mean_zero g h hr hR hR1 ha h0,
    Complex.zero_re] using hi

end Strichartz.Free.Stability.SixProbe.RadialWitness
