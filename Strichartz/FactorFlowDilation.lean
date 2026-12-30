module

public import Strichartz.FactorFlowSlices
import all Strichartz.FactorFlowSlices
public import Strichartz.PolarDefs
import all Strichartz.PolarDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Dilation and the plane and line oscillator isometries -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens
namespace Dilate
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {r : ℝ} {p : X → ℂ}

theorem sq_integral (f : X → ℝ) (hr : r ≠ 0) :
    (∫ x, f (r • x)) = |(r^Module.finrank ℝ X)⁻¹| * ∫ x, f x := by
  have hh : (∫ x, f (r • x)) = ∫ x, f x ∂Measure.map (fun x => r • x) volume :=
    (integral_map_equiv (Homeomorph.smul (isUnit_iff_ne_zero.2 hr).unit).toMeasurableEquiv f).symm
  rw [hh,Measure.map_addHaar_smul volume hr,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]

theorem sq_finite (f : X → ℝ) (hr : r ≠ 0) (hf : Integrable f) :
    Integrable (fun x => f (r • x)) := by
  let e := ((Homeomorph.smul (isUnit_iff_ne_zero.2 hr).unit).toMeasurableEquiv : X ≃ᵐ X)
  apply (integrable_map_equiv e f).mp
  change Integrable f (Measure.map (fun x => r • x) volume)
  rw [Measure.map_addHaar_smul volume hr]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem unitary (hr : r ≠ 0) (hp : Measurable p)
    (ha : ∀ x, ‖p x‖^2 = |r^Module.finrank ℝ X|) :
    ∃ L : Lp ℂ 2 (volume : Measure X) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure X),
      ∀ f, ∀ᵐ x ∂volume, L f x = p x * f (r • x) := by
  let F := fun (f : Lp ℂ 2 (volume : Measure X)) (x : X) => p x * f (r • x)
  have q := Measure.quasiMeasurePreserving_smul (volume : Measure X) hr
  have hi (f : Lp ℂ 2 (volume : Measure X)) : MemLp (F f) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      (hp.aestronglyMeasurable.mul ((Lp.memLp f).aestronglyMeasurable.comp_quasiMeasurePreserving q))).mpr
    have h := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
    simpa only [Pi.mul_apply,Function.comp_apply,F,norm_mul,mul_pow,ha] using
      (sq_finite _ hr h).const_mul |r^Module.finrank ℝ X|
  let T := fun f => (hi f).toLp (F f)
  have he f : ∀ᵐ x ∂volume, T f x = p x * f (r • x) := (hi f).coeFn_toLp
  have hadd (f g) : T (f+g) = T f + T g := by
    apply Lp.ext
    filter_upwards [he (f+g),he f,he g,Lp.coeFn_add (T f) (T g),
      q.ae (Lp.coeFn_add f g)] with x hx hf hg ha hb
    simp only [hx,hb,ha,Pi.add_apply,hf,hg,mul_add]
  have hsmul (c : ℂ) (f) : T (c • f) = c • T f := by
    apply Lp.ext
    filter_upwards [he (c • f),he f,Lp.coeFn_smul c (T f),
      q.ae (Lp.coeFn_smul c f)] with x hx hf ha hb
    simp only [hx,hb,ha,Pi.smul_apply,hf,smul_eq_mul]
    ring
  have hnorm (f) : ‖T f‖ = ‖f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    have ht : (∫ x, ‖T f x‖^2) = ∫ x, |r^Module.finrank ℝ X| * ‖f (r • x)‖^2 := by
      refine integral_congr_ae ?_
      filter_upwards [he f] with x hx
      rw [hx,norm_mul,mul_pow,ha]
    rw [ht,integral_const_mul,sq_integral (fun x => ‖f x‖^2) hr,← mul_assoc,abs_inv,
      mul_inv_cancel₀ (abs_ne_zero.mpr (pow_ne_zero _ hr)),one_mul]
  exact ⟨⟨⟨⟨T,hadd⟩,hsmul⟩,hnorm⟩,he⟩

theorem lift (T : A →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure X)) (u : A → X → ℂ)
    (hu : ∀ f, ⇑(T f) =ᵐ[volume] u f) (hr : r ≠ 0) (hp : Measurable p)
    (ha : ∀ x, ‖p x‖^2 = |r^Module.finrank ℝ X|) :
    ∃ L : A →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure X),
      ∀ f, ⇑(L f) =ᵐ[volume] fun x => p x * u f (r • x) := by
  obtain ⟨D,hD⟩ := unitary hr hp ha
  refine ⟨D.comp T,fun f => ?_⟩
  filter_upwards [hD (T f), (Measure.quasiMeasurePreserving_smul volume hr).ae (hu f)]
    with x h₁ h₂
  exact h₁.trans (congrArg (p x * ·) h₂)

theorem reflect (F : A → X → ℂ)
    (h : ∃ L : A →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure X), ∀ f, ⇑(L f) =ᵐ[volume] F f) :
    ∃ L : A →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure X),
      ∀ f, ⇑(L f) =ᵐ[volume] fun x => F f (-x) := by
  obtain ⟨T,hT⟩ := h
  simpa only [one_mul,neg_one_smul] using
    lift T F hT (show (-1:ℝ) ≠ 0 by norm_num) (measurable_const (a := (1:ℂ)))
      (fun _ => by simp [abs_pow])

end Dilate

theorem angle_windows : ∀ᵐ θ ∂angle, θ ∈ window ∨ θ-π ∈ window := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (show MeasurableSet period from measurableSet_Ioc),
    ae_restrict_of_ae (volume.ae_ne (π/2)),
    ae_restrict_of_ae (volume.ae_ne (π/2+π))] with θ h ha hb
  rcases ha.lt_or_gt with ht|ht
  · exact .inl ⟨h.1,ht⟩
  · exact .inr ⟨by linarith only [ht],by linarith only [lt_of_le_of_ne h.2 hb]⟩

theorem haar_plane : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
  unfold Plane
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

theorem planeFirst_isometry {θ : ℝ} (hθ : θ ∈ window) :
    ∃ L : PlaneH →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane),
      ∀ g, ⇑(L g) =ᵐ[volume] planeFirst g θ := by
  letI := haar_plane
  have hc := cos_pos_of_mem_Ioo hθ
  let T : PlaneH →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane) :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ plane_coord_preserving).comp
      (DimFlow.evolve (time θ)).toLinearIsometry
  have he (g : PlaneH) : ⇑(T g) =ᵐ[volume] fun x => planeRep g (time θ,x) :=
    (Lp.coeFn_compMeasurePreserving (planeFlow (time θ) g) plane_coord_preserving).trans
      (Filter.EventuallyEq.symm (planeRep_slice g (time θ)))
  let p := fun x : Plane => Complex.exp (↑((2*θ-(x.1^2+x.2^2)*tan θ)/2:ℝ) * Complex.I) *
    (↑((cos θ)⁻¹):ℂ)
  have hp : Measurable p := by unfold p; fun_prop
  have ha : ∀ x : Plane, ‖p x‖^2 = |((cos θ)⁻¹)^Module.finrank ℝ Plane| := by
    intro x
    rw [show Module.finrank ℝ Plane = 2 by simp [Plane,Module.finrank_prod]]
    unfold p
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      ← abs_pow]
  have h := Dilate.lift (X:=Plane) (A:=PlaneH) (r:=(cos θ)⁻¹) (p:=p)
    T (fun g x => planeRep g (time θ,x)) he (inv_pos.mpr hc).ne' hp ha
  exact h

theorem lineFirst_isometry {θ : ℝ} (hθ : θ ∈ window) :
    ∃ L : LineH →ₗᵢ[ℂ] LineH, ∀ v, ⇑(L v) =ᵐ[volume] lineFirst v θ := by
  have hc := cos_pos_of_mem_Ioo hθ
  let T : LineH →ₗᵢ[ℂ] LineH := (DimFlow.evolve (time θ)).toLinearIsometry
  have he (v : LineH) : ⇑(T v) =ᵐ[volume] fun x => lineRep v (time θ,x) :=
    Filter.EventuallyEq.symm (lineRep_slice v (time θ))
  let p := fun x : ℝ => Complex.exp (↑((θ-x^2*tan θ)/2:ℝ) * Complex.I) *
    (↑(((cos θ)^(1/2:ℝ))⁻¹):ℂ)
  refine Dilate.lift T _ he (inv_pos.mpr hc).ne' (p := p) (by unfold p; fun_prop) ?_
  intro x
  unfold p
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    ← abs_pow,inv_pow,← Real.rpow_mul_natCast hc.le]
  norm_num

theorem planeOsc_isometry :
    ∀ᵐ θ ∂angle, ∃ L : PlaneH →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane),
      ∀ g, ⇑(L g) =ᵐ[volume] planeOsc g θ := by
  letI := haar_plane
  filter_upwards [angle_windows] with θ h
  by_cases ht : θ ∈ window
  · obtain ⟨L,hL⟩ := planeFirst_isometry ht
    refine ⟨L,fun g => ?_⟩
    filter_upwards [hL g] with x hx
    rw [hx,planeOsc,if_pos ht]
  · obtain ⟨L,hL⟩ :=
      Dilate.reflect (fun g => planeFirst g (θ-π)) (planeFirst_isometry (h.resolve_left ht))
    refine ⟨L,fun g => ?_⟩
    filter_upwards [hL g] with x hx
    rw [hx,planeOsc,if_neg ht]

theorem lineOsc_isometry :
    ∀ᵐ θ ∂angle, ∃ L : LineH →ₗᵢ[ℂ] LineH,
      ∀ v, ⇑(L v) =ᵐ[volume] lineOsc v θ := by
  filter_upwards [angle_windows] with θ h
  by_cases ht : θ ∈ window
  · obtain ⟨L,hL⟩ := lineFirst_isometry ht
    refine ⟨L,fun v => ?_⟩
    filter_upwards [hL v] with x hx
    rw [hx,lineOsc,if_pos ht]
  · obtain ⟨L,hL⟩ :=
      Dilate.reflect (fun v => lineFirst v (θ-π)) (lineFirst_isometry (h.resolve_left ht))
    refine ⟨L,fun v => ?_⟩
    filter_upwards [hL v] with x hx
    rw [hx,lineOsc,if_neg ht]

end Strichartz.Free
