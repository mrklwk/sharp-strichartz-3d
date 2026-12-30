module

public import Strichartz.ZonalGram
import all Strichartz.ZonalGram

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The spherical mean

Push the uniform law of the open unit ball forward by radial projection.
To work on the ambient vector space of all functions, first extend the
ball integral linearly, then precompose with radial projection. Only
integrable functions are assigned a probabilistic interpretation.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Zonal
open Tensor

namespace Spherical

def ball : Measure R3 := volume.restrict (Metric.ball 0 1)

instance : IsFiniteMeasure ball := by
  constructor
  rw [ball,Measure.restrict_apply_univ]
  exact measure_ball_lt_top

theorem ball_pos : 0 < ball.real Set.univ := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top ball _)
  rw [ball,Measure.restrict_apply_univ]
  exact (Metric.measure_ball_pos volume 0 zero_lt_one).ne'

theorem axis_norm : ‖axis 0‖ = 1 := by
  have h : ‖axis 0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,axis_dot]
    simp [xyz,axis,coord]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow 2).symm)

open Classical in
def dir (x : R3) : R3 :=
  if x = 0 then axis 0 else ‖x‖⁻¹ • x

theorem dir_norm (x : R3) : ‖dir x‖ = 1 := by
  by_cases hx : x = 0
  · simp [dir,hx,axis_norm]
  · simp [dir,hx,norm_smul]

theorem dir_measurable : Measurable dir := by
  unfold dir
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.norm.inv.smul measurable_id)

theorem integrable {f : V} (hc : Continuous f) :
    Integrable (f ∘ dir) ball := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:R3) 1).exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_const C).mono' (hc.measurable.comp dir_measurable).aestronglyMeasurable
    (.of_forall fun x => hC _ (by simp [dir_norm]))

def domain : Submodule ℝ V where
  carrier := { f | Integrable f ball }
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun {_ _} hf hg => Integrable.add hf hg
  smul_mem' := fun c _ hf => Integrable.smul c hf

def integral : domain →ₗ[ℝ] ℝ where
  toFun f := (∫ x, f.val x ∂ball) / ball.real Set.univ
  map_add' f g := by
    change (∫ x, f.val x + g.val x ∂ball) / _ = _
    rw [integral_add f.property g.property,add_div]
  map_smul' c f := by
    change (∫ x, c * f.val x ∂ball) / _ = c * _
    rw [integral_const_mul,mul_div_assoc]

def restrict : V →ₗ[ℝ] V where
  toFun f := f ∘ dir
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem invariant (L : R3 ≃ₗᵢ[ℝ] R3) (f : V) :
    (∫ x, f (L (dir x)) ∂ball) = ∫ x, f (dir x) ∂ball := by
  have hL : MeasurePreserving L ball ball := by
    have h := L.measurePreserving.restrict_preimage
      (show MeasurableSet (Metric.ball (0:R3) 1) from measurableSet_ball)
    rw [show L ⁻¹' Metric.ball (0:R3) 1 = Metric.ball (0:R3) 1 by
      simpa only [map_zero] using L.isometry.preimage_ball 0 1] at h
    exact h
  have ha : ∀ᵐ x : R3 ∂ball, x ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  refine Eq.trans ?_ (hL.integral_comp L.toHomeomorph.measurableEmbedding (f ∘ dir))
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  have hn : L x ≠ 0 := by rw [← map_zero L]; exact L.injective.ne hx
  simp only [Function.comp_apply,dir,if_neg hx,if_neg hn,L.norm_map,map_smul]

end Spherical

def avg : V →ₗ[ℝ] ℝ :=
  Spherical.integral.exists_extend.choose.comp Spherical.restrict

theorem avg_U (k : ℕ) (f : V) : avg (U k f) = avg f := by
  have h : Spherical.restrict (U k f) = Spherical.restrict f := by
    ext x
    change R (Spherical.dir x)^k * f (Spherical.dir x) = _
    rw [R,Spherical.dir_norm,one_pow,one_pow,one_mul]
    rfl
  exact congrArg Spherical.integral.exists_extend.choose h

open Spherical in
theorem avg_integral {f : V} (hc : Continuous f) :
    avg f = (∫ x, f (dir x) ∂ball) / ball.real Set.univ :=
  LinearMap.congr_fun Spherical.integral.exists_extend.choose_spec ⟨_,integrable hc⟩

theorem avg_one : avg (fun _ => 1) = 1 := by
  rw [avg_integral continuous_const,integral_const,smul_eq_mul,mul_one,
    div_self Spherical.ball_pos.ne']

theorem avg_isometry (L : R3 ≃ₗᵢ[ℝ] R3) {f : V} (hc : Continuous f) :
    avg (f ∘ L) = avg f := by
  rw [avg_integral (hc.comp L.continuous),avg_integral hc,Function.comp_def,
    Spherical.invariant]

end Strichartz.Free.Gauss.Zonal
