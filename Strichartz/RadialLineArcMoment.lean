module

public import Strichartz.RadialLineComplement
import all Strichartz.RadialLineComplement

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Sixth and fractional-tenth moment tangents integrated on the actual
complementary physical time arc. No radial bound is assumed. -/
noncomputable section
open MeasureTheory Real Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Gauss.OscTime RadialWitness

theorem complementary_tangent_integral (g : LineH) {r R φ q b : ℝ} {P : ℝ → ℝ}
    (hr : 0<r) (hR : 0≤R) (hR1 : R<1) (hφ : 0≤φ) (hφ1 : φ<π)
    (hP : Integrable P)
    (ht : ∀ᵐ t : ℝ ∂volume,μ (r:ℂ) t*
      (q*(⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re-b)≤P t) :
    q*(⟪g,unitPacket (a:=(r:ℂ)) hr 0⟫_ℂ-arcDisk (a:=(r:ℂ)) g hr R φ).re-
      b*(1-φ/π)≤∫t in (physicalArc r φ)ᶜ,P t := by
  have hb := weighted_pairing_integrable (a:=(r:ℂ)) hr g hR hR1 (show Continuous (fun t => conj (ρ (r:ℂ) t)) from (ρ_cont hr).star)
    (fun t => by rw [Complex.norm_conj,ρ_norm hr])
  have hbr : Integrable (fun t : ℝ => μ (r:ℂ) t*
      (⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re) := by
    have hh := hb.re
    change Integrable (fun t : ℝ => ((μ (r:ℂ) t:ℂ)*
      ⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re) at hh
    simpa only [Complex.re_ofReal_mul] using hh
  have he : (fun t : ℝ => μ (r:ℂ) t*
      (q*(⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re-b))=
      fun t => q*(μ (r:ℂ) t*(⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re)-μ (r:ℂ) t*b := by
    ext t
    ring
  have hl : Integrable (fun t : ℝ => μ (r:ℂ) t*
      (q*(⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re-b)) := by
    rw [he]
    exact (hbr.const_mul q).sub ((μ_integrable (a:=(r:ℂ)) hr).mul_const b)
  have hh := integral_mono_ae (μ:=volume.restrict (physicalArc r φ)ᶜ)
    hl.restrict hP.restrict (ae_restrict_of_ae ht)
  have hi : (∫t in (physicalArc r φ)ᶜ,μ (r:ℂ) t*
      (⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re)=
      (⟪g,unitPacket (a:=(r:ℂ)) hr 0⟫_ℂ-arcDisk (a:=(r:ℂ)) g hr R φ).re := by
    have hre := integral_re (μ:=volume.restrict (physicalArc r φ)ᶜ) hb.restrict
    change (∫t in (physicalArc r φ)ᶜ,((μ (r:ℂ) t:ℂ)*
      ⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re)=_ at hre
    simp only [Complex.re_ofReal_mul] at hre
    exact hre.trans (congrArg Complex.re (physicalArc_complement_disk g hr hR hR1 hφ hφ1))
  rw [he,integral_sub (hbr.const_mul q).restrict ((μ_integrable (a:=(r:ℂ)) hr).mul_const b).restrict,
    integral_const_mul,integral_mul_const,hi,physicalArc_complement_mass hr hφ hφ1] at hh
  convert hh using 1 <;> ring

end Strichartz.Free.Stability.SixProbe.RadialLine
namespace Strichartz.Free.Decomposition
open Stability.SixProbe.RadialLine Stability.SixProbe.RadialWitness Gauss.Line.Fock
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem P₆_complement_radial {r φ : ℝ} (hr : 0<r) (hφ : 0≤φ) (hφ1 : φ<π) :
    6*(⟪d.v o₁,unitPacket (a:=(r:ℂ)) hr 0⟫_ℂ-arcDisk (a:=(r:ℂ)) (d.v o₁) hr (2/3) φ).re-
      5*(1-φ/π)≤∫t in (physicalArc r φ)ᶜ,d.P₆ t := by
  apply complementary_tangent_integral (d.v o₁) hr (by norm_num) (by norm_num) hφ hφ1
    (d.free_sixth o₁).1.integral_prod_left
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using! d.P₆_radial_tangent (a:=(r:ℂ)) hr

theorem lineCube_complement_radial {r φ : ℝ} (hr : 0<r) (hφ : 0≤φ) (hφ1 : φ<π) :
    10*(⟪d.v o₁,unitPacket (a:=(r:ℂ)) hr 0⟫_ℂ-arcDisk (a:=(r:ℂ)) (d.v o₁) hr (2/5) φ).re-
      9*(1-φ/π)≤∫t in (physicalArc r φ)ᶜ,Extract.slice d.lineCube t/Lens.constant := by
  apply complementary_tangent_integral (d.v o₁) hr (by norm_num) (by norm_num) hφ hφ1
    ((Extract.slice_full d.lineCube).1.div_const _)
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using d.lineCube_radial_tangent (a:=(r:ℂ)) hr

/-- Concrete physical line arc bound from the two exact Gaussian tangents. -/
theorem arcLine_radial {r φ : ℝ} {c : TwoArcs.Data}
    (hr : 0<r) (hφ : 0≤φ) (hφ1 : φ<π)
    (hc₃ : 0≤c.c₃) (hc₄ : 0≤c.c₄) (hq₀ : 0<c.q₀) (hq : c.q₀≤c.q₁) :
    TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2)*
      (c.c₃*(6*(⟪d.v o₁,unitPacket (a:=(r:ℂ)) hr 0⟫_ℂ-
        arcDisk (a:=(r:ℂ)) (d.v o₁) hr (2/3) φ).re-5*(1-φ/π))+
      c.c₄*(10*(⟪d.v o₁,unitPacket (a:=(r:ℂ)) hr 0⟫_ℂ-
        arcDisk (a:=(r:ℂ)) (d.v o₁) hr (2/5) φ).re-9*(1-φ/π)))≤
      d.arcLine c (physicalArc r φ) := by
  have hi : c.q₁⁻¹≤c.q₀⁻¹ := inv_anti₀ hq₀ hq
  have hq₁ : 0<c.q₁ := hq₀.trans_le hq
  have ha : 0≤TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2) := by
    have hh : c.q₁⁻¹^2≤c.q₀⁻¹^2 := pow_le_pow_left₀ (inv_nonneg.mpr hq₁.le) hi 2
    exact mul_nonneg (by norm_num [TwoArcs.α]) (sub_nonneg.mpr hh)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (d.P₆_complement_radial hr hφ hφ1) hc₃)
    (mul_le_mul_of_nonneg_left (d.lineCube_complement_radial hr hφ hφ1) hc₄)) ha

end Strichartz.Free.Decomposition
