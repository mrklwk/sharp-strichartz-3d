module

public import Strichartz.RadialAssembly30Moment
import all Strichartz.RadialAssembly30Moment

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The amplitude tangents integrated on the same physical arcs. -/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Decomposition
open Stability.SixProbe Stability.SixProbe.RadialWitness Stability.SixProbe.RadialLine
open Gauss Gauss.OscTime Gauss.Line.Fock
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem P₄_radial_tangent_amplitude {p : PlaneH} {a C : ℂ} {β : ℝ}
    (ha : 0<a.re) (hp : ‖p‖=1) (hβ : 0≤β)
    (he : ∀ᵐ x ∂volume,p x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) :
    ∀ᵐ t : ℝ ∂volume, μ a t*
      (4*β^3*(⟪d.g o₁,RadialWitness.disk p a.re 0 ((1/2:ℂ)*conj (ρ a t))⟫_ℂ).re-3*β^4)≤d.P₄ t := by
  filter_upwards [d.P₄_slice_integrable] with t ht
  rw [d.P₄_flow]
  exact free_quartic_tangent_amplitude (d.g o₁) ha hp hβ he t ht

theorem P₆_radial_tangent_amplitude {a : ℂ} {β : ℝ} (ha : 0<a.re) (hβ : 0≤β) :
    ∀ᵐ t : ℝ ∂volume,μ a t*
      (6*β^5*(⟪d.v o₁,diskAt ha ((2/3:ℂ)*conj (ρ a t))⟫_ℂ).re-5*β^6)≤d.P₆ t := by
  filter_upwards [d.P₆_slice_integrable] with t ht
  rw [d.P₆_flow]
  exact free_sixth_tangent_amplitude ha (d.v o₁) t hβ ht

theorem lineCube_radial_tangent_amplitude {a : ℂ} {β : ℝ} (ha : 0<a.re) (hβ : 0≤β) :
    ∀ᵐ t : ℝ ∂volume,μ a t*
      (10*β^9*(⟪d.v o₁,diskAt ha ((2/5:ℂ)*conj (ρ a t))⟫_ℂ).re-9*β^10)≤
        Extract.slice d.lineCube t/Lens.constant := by
  filter_upwards [d.P₆_slice_integrable] with t ht
  rw [d.lineCube_slice_flow]
  exact free_tenth_tangent_amplitude ha (d.v o₁) t hβ (sixth_implies_fractional _ ht)

theorem P₄_arc_radial_amplitude {p : PlaneH} {r φ β : ℝ} {C : ℂ}
    (hr : 0<r) (hp : ‖p‖=1) (hβ : 0≤β)
    (he : ∀ᵐ x ∂volume,p x=C*Complex.exp (-(r:ℂ)*(↑‖x‖:ℂ)^2/2))
    (hφ : 0≤φ) (hφ1 : φ<π) :
    4*β^3*(RadialWitness.arcDisk (d.g o₁) p r 0 (1/2) φ).re-3*β^4*φ/π≤∫t in physicalArc r φ,d.P₄ t := by
  have hc := pure_gaussian_centered hr hp he
  have hb := backward_pairing_integrable (d.g o₁) hr hc
  have hbr : Integrable (fun t : ℝ => μ (r:ℂ) t*
      (⟪d.g o₁,RadialWitness.disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re) := by
    have hh := hb.re
    change Integrable (fun t : ℝ => ((μ (r:ℂ) t:ℂ)*
      ⟪d.g o₁,RadialWitness.disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re) at hh
    simpa only [Complex.re_ofReal_mul] using hh
  have hl : Integrable (fun t : ℝ => μ (r:ℂ) t*
      (4*β^3*(⟪d.g o₁,RadialWitness.disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re-3*β^4)) := by
    convert (hbr.const_mul (4*β^3)).sub ((μ_integrable (a:=(r:ℂ)) hr).mul_const (3*β^4)) using 1
    ext t
    simp only [Pi.sub_apply]
    ring
  have hP : Integrable d.P₄ := (d.free_fourth o₁).1.integral_prod_left
  have hh := integral_mono_ae (μ:=volume.restrict (physicalArc r φ)) hl.restrict hP.restrict
    (ae_restrict_of_ae (d.P₄_radial_tangent_amplitude hr hp hβ he))
  have hi : (∫t in physicalArc r φ,μ (r:ℂ) t*
      (⟪d.g o₁,RadialWitness.disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re)=
      (RadialWitness.arcDisk (d.g o₁) p r 0 (1/2) φ).re := by
    have hrp := integral_re (μ:=volume.restrict (physicalArc r φ)) hb.restrict
    change (∫t in physicalArc r φ, ((μ (r:ℂ) t:ℂ)*
      ⟪d.g o₁,RadialWitness.disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re)=_ at hrp
    simp only [Complex.re_ofReal_mul] at hrp
    have ht := physicalArc_backward_disk (d.g o₁) p 0 (1/2) hr hφ hφ1
    norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at ht
    exact hrp.trans (congrArg Complex.re ht)
  have hex : (fun t : ℝ => μ (r:ℂ) t*
      (4*β^3*(⟪d.g o₁,RadialWitness.disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re-3*β^4))=
      fun t => 4*β^3*(μ (r:ℂ) t*(⟪d.g o₁,RadialWitness.disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re)-
        μ (r:ℂ) t*(3*β^4) := by ext t; ring
  rw [hex,integral_sub (hbr.const_mul (4*β^3)).restrict ((μ_integrable (a:=(r:ℂ)) hr).mul_const (3*β^4)).restrict,
    integral_const_mul,integral_mul_const,hi,physicalArc_mass hr hφ hφ1] at hh
  convert hh using 1 <;> ring

theorem arcPlane_radial_amplitude {p : PlaneH} {r φ β : ℝ} {C : ℂ} {c : TwoArcs.Data}
    (hr : 0<r) (hp : ‖p‖=1) (hβ : 0≤β)
    (he : ∀ᵐ x ∂volume,p x=C*Complex.exp (-(r:ℂ)*(↑‖x‖:ℂ)^2/2))
    (hφ : 0≤φ) (hφ1 : φ<π) (hc : 0≤c.c₁) (hq : c.q₀≤c.q₁) :
    TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)*
      (4*β^3*(RadialWitness.arcDisk (d.g o₁) p r 0 (1/2) φ).re-3*β^4*φ/π)≤
        d.arcPlane c (physicalArc r φ) := by
  exact mul_le_mul_of_nonneg_left (d.P₄_arc_radial_amplitude hr hp hβ he hφ hφ1)
    (by have hq' : 0≤c.q₁-c.q₀ := sub_nonneg.mpr hq; unfold TwoArcs.α; positivity)

theorem P₆_complement_radial_amplitude {r φ β : ℝ} (hr : 0<r) (hβ : 0≤β) (hφ : 0≤φ) (hφ1 : φ<π) :
    6*β^5*(⟪d.v o₁,unitPacket (a:=(r:ℂ)) hr 0⟫_ℂ-RadialLine.arcDisk (a:=(r:ℂ)) (d.v o₁) hr (2/3) φ).re-
      5*β^6*(1-φ/π)≤∫t in (physicalArc r φ)ᶜ,d.P₆ t := by
  apply complementary_tangent_integral (d.v o₁) hr (by norm_num) (by norm_num) hφ hφ1
    (d.free_sixth o₁).1.integral_prod_left
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using! d.P₆_radial_tangent_amplitude (a:=(r:ℂ)) hr hβ

theorem lineCube_complement_radial_amplitude {r φ β : ℝ} (hr : 0<r) (hβ : 0≤β) (hφ : 0≤φ) (hφ1 : φ<π) :
    10*β^9*(⟪d.v o₁,unitPacket (a:=(r:ℂ)) hr 0⟫_ℂ-RadialLine.arcDisk (a:=(r:ℂ)) (d.v o₁) hr (2/5) φ).re-
      9*β^10*(1-φ/π)≤∫t in (physicalArc r φ)ᶜ,Extract.slice d.lineCube t/Lens.constant := by
  apply complementary_tangent_integral (d.v o₁) hr (by norm_num) (by norm_num) hφ hφ1
    ((Extract.slice_full d.lineCube).1.div_const _)
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using d.lineCube_radial_tangent_amplitude (a:=(r:ℂ)) hr hβ

/-- Concrete physical line arc bound from the two exact Gaussian tangents. -/
theorem arcLine_radial_amplitude {r φ β : ℝ} {c : TwoArcs.Data}
    (hr : 0<r) (hβ : 0≤β) (hφ : 0≤φ) (hφ1 : φ<π)
    (hc₃ : 0≤c.c₃) (hc₄ : 0≤c.c₄) (hq₀ : 0<c.q₀) (hq : c.q₀≤c.q₁) :
    TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2)*
      (c.c₃*(6*β^5*(⟪d.v o₁,unitPacket (a:=(r:ℂ)) hr 0⟫_ℂ-
        RadialLine.arcDisk (a:=(r:ℂ)) (d.v o₁) hr (2/3) φ).re-5*β^6*(1-φ/π))+
      c.c₄*(10*β^9*(⟪d.v o₁,unitPacket (a:=(r:ℂ)) hr 0⟫_ℂ-
        RadialLine.arcDisk (a:=(r:ℂ)) (d.v o₁) hr (2/5) φ).re-9*β^10*(1-φ/π)))≤
      d.arcLine c (physicalArc r φ) := by
  have hi : c.q₁⁻¹≤c.q₀⁻¹ := inv_anti₀ hq₀ hq
  have hq₁ : 0<c.q₁ := hq₀.trans_le hq
  have ha : 0≤TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2) := by
    have hh : c.q₁⁻¹^2≤c.q₀⁻¹^2 := pow_le_pow_left₀ (inv_nonneg.mpr hq₁.le) hi 2
    exact mul_nonneg (by norm_num [TwoArcs.α]) (sub_nonneg.mpr hh)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (d.P₆_complement_radial_amplitude hr hβ hφ hφ1) hc₃)
    (mul_le_mul_of_nonneg_left (d.lineCube_complement_radial_amplitude hr hβ hφ hφ1) hc₄)) ha

end Strichartz.Free.Decomposition
