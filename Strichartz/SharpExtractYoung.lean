module

public import Strichartz.SmoothLeading
import all Strichartz.SmoothLeading

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Interpolation for the leading product at each free time -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Extract
open Lens Variational

private theorem young (g : ℂ) {C : ℝ} (hc : 0 ≤ C) :
    3*(‖g‖^(10/3:ℝ) * C) ≤ (1/2)*(4*‖g‖^2*‖g‖^2) + C^3*‖g‖^2 := by
  let u := ‖g‖^(1/3:ℝ)
  have h₂ : u^6 = ‖g‖^2 := by
    unfold u
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  have h₁ : u^10 = ‖g‖^(10/3:ℝ) := by
    unfold u
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  rw [← h₁,← h₂]
  linarith only [show 0 ≤ u^6*(u^2-C)^2*(2*u^2+C) by positivity]

theorem young_slice {g : Plane → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (h₂ : Integrable (fun x => ‖g x‖^2))
    (he : (∫ x, ‖g x‖^2) = 1)
    (h₄ : Integrable (fun x => 4*‖g x‖^2*‖g x‖^2)) :
    3*(Strichartz.mass volume g * C) ≤
      (1/2)*(∫ x, 4*‖g x‖^2*‖g x‖^2) + C^3 := by
  have ha := h₄.const_mul (1/2)
  have hb := h₂.const_mul (C^3)
  have hu := integral_mono_of_nonneg
    (f := fun x => 3*(‖g x‖^(10/3:ℝ) * C))
    (ae_of_all _ (fun _ => by dsimp; positivity)) (ha.add hb)
    (ae_of_all _ (fun x => young _ hc))
  rw [integral_add' ha hb,integral_const_mul,integral_mul_const,
    integral_const_mul,integral_const_mul,he,mul_one] at hu
  exact hu

theorem plane_unit {g : PlaneH} (hg : ‖g‖ = 1) (t : ℝ) :
    Integrable (fun x => ‖planeRep g (t,x)‖^2) ∧
    (∫ x, ‖planeRep g (t,x)‖^2) = 1 := by
  let G := Lp.compMeasurePreservingₗᵢ ℂ (WithLp.toLp 2 : Plane → Plane₂)
    plane_coord_preserving (planeFlow t g)
  have hu : ‖G‖ = 1 := by
    unfold G
    rw [LinearIsometry.norm_map,planeFlow_norm,hg]
  have he : ⇑G =ᵐ[volume] fun x => planeRep g (t,x) :=
    (Lp.coeFn_compMeasurePreserving (planeFlow t g) plane_coord_preserving).trans
      (Filter.EventuallyEq.symm (planeRep_slice g t))
  have hs : (fun x => ‖G x‖^2) =ᵐ[volume] fun x => ‖planeRep g (t,x)‖^2 :=
    he.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h
  refine ⟨((memLp_two_iff_integrable_sq_norm (Lp.memLp G).aestronglyMeasurable).mp (Lp.memLp G)).congr hs,?_⟩
  rw [← integral_congr_ae hs]
  have hi := real_inner_self_eq_norm_sq G
  rw [L2.inner_def,hu,one_pow] at hi
  simpa only [real_inner_self_eq_norm_sq] using hi

theorem product_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X × Y → ℂ} {g : X → ℂ} {v : Y → ℂ}
    (he : ∀ᵐ z ∂μ.prod ν, f z = g z.1 * v z.2) :
    Strichartz.mass (μ.prod ν) f = Strichartz.mass μ g * Strichartz.mass ν v := by
  unfold Strichartz.mass
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

def slice (F : H) (t : ℝ) := Strichartz.mass volume (fun x => U F (t,x))

theorem slice_full (F : H) :
    Integrable (slice F) ∧ (∫ t, slice F t) = J F :=
  ⟨(finite F).integral_prod_left,(integral_prod _ (finite F)).symm⟩

theorem slice_product (g : PlaneH) (v : LineH) (t : ℝ) :
    slice (separatedInput g v) t = Strichartz.mass volume (fun x => planeRep g (t,x)) *
      Strichartz.mass volume (fun y => lineRep v (t,y)) :=
  product_mass (μ := (volume : Measure Plane)) (ν := (volume : Measure ℝ))
    (f := fun z => U (separatedInput g v) (t,z))
    (g := fun x => planeRep g (t,x)) (v := fun y => lineRep v (t,y)) (flow_factor_rep t g v)

end Strichartz.Free.Extract
