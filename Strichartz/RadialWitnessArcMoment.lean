module

public import Strichartz.RadialWitnessFlowMoment
import all Strichartz.RadialWitnessFlowMoment
public import Strichartz.RadialWitnessTimeArc
import all Strichartz.RadialWitnessTimeArc

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! An actual `arcPlane` lower bound. The physical fourth moment is
connected to its convergent radial coefficient series by tangency and
exact free-time arc transport. -/
noncomputable section
open MeasureTheory Real Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss Gauss.OscTime

theorem backward_pairing_integrable (g : PlaneH) {p : PlaneH} {a : ℂ}
    (ha : 0<a.re) (hc : centered p a.re 0) :
    Integrable (fun t : ℝ => (μ a t:ℂ)*
      ⟪g,disk p a.re 0 ((1/2:ℂ)*conj (ρ a t))⟫_ℂ) := by
  have hf : Continuous (fun t : ℝ => ⟪g,disk p a.re 0 ((1/2:ℂ)*conj (ρ a t))⟫_ℂ) := by
    exact (direction.holomorphic g hc ha).continuousOn.comp_continuous
      ((ρ_cont ha).star.const_mul (1/2:ℂ)) (fun t => by simpa using backward_half_range ha t)
  apply ((μ_integrable ha).mul_const (2*‖g‖)).mono'
    ((Complex.continuous_ofReal.comp (μ_cont ha)).mul hf).aestronglyMeasurable
  refine .of_forall fun t => ?_
  have hn := disk_norm_sq hc ha (backward_half_range ha t)
  rw [norm_mul,Complex.norm_conj,ρ_norm ha,mul_one] at hn
  norm_num at hn
  have hb : ‖disk p a.re 0 ((1/2:ℂ)*conj (ρ a t))‖≤2 := by
    nlinarith [norm_nonneg (disk p a.re 0 ((1/2:ℂ)*conj (ρ a t)))]
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (μ_pos ha t).le]
  apply mul_le_mul_of_nonneg_left _ (μ_pos ha t).le
  have hh := (norm_inner_le_norm (𝕜:=ℂ) g (disk p a.re 0 ((1/2:ℂ)*conj (ρ a t)))).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg g))
  linarith only [hh]

theorem physicalArc_backward_disk (g p : PlaneH) {r φ : ℝ} (y : Plane₂) (R : ℝ)
    (hr : 0<r) (hφ : 0≤φ) (hφ1 : φ<π) :
    (∫t in physicalArc r φ,(μ (r:ℂ) t:ℂ)*
      ⟪g,disk p r y ((R:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ)=arcDisk g p r y R φ := by
  have hsub : Ioc (-φ/2) (φ/2)⊆Lens.window := by
    intro θ hθ
    constructor <;> linarith [hθ.1,hθ.2]
  rw [physicalArc,physical_time_arc_integral hr measurableSet_Ioc hsub
    (fun w : ℂ => ⟪g,disk p r y ((R:ℂ)*conj w)⟫_ℂ)]
  let f : ℝ → ℂ := fun θ => ⟪g,disk p r y ((R:ℂ)*Complex.exp (-Complex.I*(θ:ℂ)))⟫_ℂ
  have he (θ : ℝ) : ⟪g,disk p r y ((R:ℂ)*conj (Complex.exp (-2*Complex.I*(θ:ℂ))))⟫_ℂ=
      f (-2*θ) := by
    dsimp only [f]
    rw [←Complex.exp_conj]
    have hx : conj (-2*Complex.I*(θ:ℂ))=-Complex.I*((-2*θ:ℝ):ℂ) := by
      simp only [map_mul,map_neg,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
      push_cast
      ring
    rw [hx]
  simp_rw [he]
  rw [←intervalIntegral.integral_of_le (show -φ/2≤φ/2 by linarith),
    intervalIntegral.integral_comp_mul_left f (by norm_num : (-2:ℝ)≠0)]
  rw [show (-2:ℝ)*(-φ/2)=φ by ring,show (-2:ℝ)*(φ/2)=-φ by ring,
    intervalIntegral.integral_symm,arcDisk]
  erw [Complex.real_smul]
  change (1/π:ℂ)*((↑((-2:ℝ)⁻¹):ℂ)*(-(∫θ in -φ..φ,f θ)))=
    (∫θ in -φ..φ,f θ)/(2*π:ℂ)
  push_cast
  ring

theorem physicalArc_mass {r φ : ℝ} (hr : 0<r) (hφ : 0≤φ) (hφ1 : φ<π) :
    (∫t in physicalArc r φ,μ (r:ℂ) t)=φ/π := by
  have hsub : Ioc (-φ/2) (φ/2)⊆Lens.window := by
    intro θ hθ
    constructor <;> linarith [hθ.1,hθ.2]
  have he := physical_time_arc_integral hr measurableSet_Ioc hsub (fun _ : ℂ => (1:ℂ))
  simp only [mul_one] at he
  rw [setIntegral_const,Real.volume_real_Ioc,show φ/2-(-φ/2)=φ by ring,
    max_eq_left hφ] at he
  erw [Complex.real_smul] at he
  rw [integral_complex_ofReal] at he
  apply Complex.ofReal_injective
  rw [physicalArc]
  change Complex.ofReal (∫t in localTime r '' Ioc (-φ/2) (φ/2),μ (r:ℂ) t)=↑(φ/π)
  rw [he]
  push_cast
  ring

end Strichartz.Free.Stability.SixProbe.RadialWitness
namespace Strichartz.Free.Decomposition
open Stability.SixProbe Stability.SixProbe.RadialWitness Gauss Gauss.OscTime
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

/-- An actual time-arc fourth moment bounds the exact physical radial pairing. -/
theorem P₄_arc_radial {p : PlaneH} {r φ : ℝ} {C : ℂ}
    (hr : 0<r) (hp : ‖p‖=1)
    (he : ∀ᵐ x ∂volume,p x=C*Complex.exp (-(r:ℂ)*(↑‖x‖:ℂ)^2/2))
    (hφ : 0≤φ) (hφ1 : φ<π) :
    4*(arcDisk (d.g o₁) p r 0 (1/2) φ).re-3*φ/π≤∫t in physicalArc r φ,d.P₄ t := by
  have hc := pure_gaussian_centered hr hp he
  have hb := backward_pairing_integrable (d.g o₁) hr hc
  have hbr : Integrable (fun t : ℝ => μ (r:ℂ) t*
      (⟪d.g o₁,disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re) := by
    have hh := hb.re
    change Integrable (fun t : ℝ => ((μ (r:ℂ) t:ℂ)*
      ⟪d.g o₁,disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re) at hh
    simpa only [Complex.re_ofReal_mul] using hh
  have hl : Integrable (fun t : ℝ => μ (r:ℂ) t*
      (4*(⟪d.g o₁,disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re-3)) := by
    convert (hbr.const_mul 4).sub ((μ_integrable (a:=(r:ℂ)) hr).mul_const 3) using 1
    ext t
    simp only [Pi.sub_apply]
    ring
  have hP : Integrable d.P₄ := (d.free_fourth o₁).1.integral_prod_left
  have hh := integral_mono_ae (μ:=volume.restrict (physicalArc r φ)) hl.restrict hP.restrict
    (ae_restrict_of_ae (d.P₄_radial_tangent hr hp he))
  have hi : (∫t in physicalArc r φ,μ (r:ℂ) t*
      (⟪d.g o₁,disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re)=
      (arcDisk (d.g o₁) p r 0 (1/2) φ).re := by
    have hrp := integral_re (μ:=volume.restrict (physicalArc r φ)) hb.restrict
    change (∫t in physicalArc r φ, ((μ (r:ℂ) t:ℂ)*
      ⟪d.g o₁,disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re)=_ at hrp
    simp only [Complex.re_ofReal_mul] at hrp
    have ht := physicalArc_backward_disk (d.g o₁) p 0 (1/2) hr hφ hφ1
    norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at ht
    exact hrp.trans (congrArg Complex.re ht)
  have hex : (fun t : ℝ => μ (r:ℂ) t*
      (4*(⟪d.g o₁,disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re-3))=
      fun t => 4*(μ (r:ℂ) t*(⟪d.g o₁,disk p r 0 ((1/2:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ).re)-
        μ (r:ℂ) t*3 := by ext t; ring
  rw [hex,integral_sub (hbr.const_mul 4).restrict ((μ_integrable (a:=(r:ℂ)) hr).mul_const 3).restrict,
    integral_const_mul,integral_mul_const,hi,physicalArc_mass hr hφ hφ1] at hh
  convert hh using 1 <;> ring

/-- The fourth-moment saving in the actual centering estimate. -/
theorem arcPlane_radial {p : PlaneH} {r φ : ℝ} {C : ℂ} {c : TwoArcs.Data}
    (hr : 0<r) (hp : ‖p‖=1)
    (he : ∀ᵐ x ∂volume,p x=C*Complex.exp (-(r:ℂ)*(↑‖x‖:ℂ)^2/2))
    (hφ : 0≤φ) (hφ1 : φ<π) (hc : 0≤c.c₁) (hq : c.q₀≤c.q₁) :
    TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)*
      (4*(arcDisk (d.g o₁) p r 0 (1/2) φ).re-3*φ/π)≤
        d.arcPlane c (physicalArc r φ) := by
  exact mul_le_mul_of_nonneg_left (d.P₄_arc_radial hr hp he hφ hφ1)
    (by have hq' : 0≤c.q₁-c.q₀ := sub_nonneg.mpr hq; unfold TwoArcs.α; positivity)

end Strichartz.Free.Decomposition
