module

public import Strichartz.SmoothBound
import all Strichartz.SmoothBound

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Free marginals of a weighted Schmidt expansion

The planar and line families evolve unitarily at each real time.
The weights in this section may differ from the Schmidt coefficients.
-/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Decomposition
open Lens ProductL2

private def freePlaneIso (t : ℝ) : PlaneH →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ plane_coord_preserving).comp
    (DimFlow.evolve t).toLinearIsometry

private def freeLineIso (t : ℝ) : LineH →ₗᵢ[ℂ] LineH :=
  (DimFlow.evolve t).toLinearIsometry

private def freeIso (t : ℝ) : H →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Lens.Space) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ coord_volume).comp (DimFlow.evolve t).toLinearIsometry

private theorem freePlaneIso_ae (t : ℝ) (g : PlaneH) :
    ⇑(freePlaneIso t g) =ᵐ[volume] fun x => planeRep g (t,x) :=
  (Lp.coeFn_compMeasurePreserving (planeFlow t g) plane_coord_preserving).trans
    (Filter.EventuallyEq.symm (planeRep_slice g t))

private theorem freeLineIso_ae (t : ℝ) (v : LineH) :
    ⇑(freeLineIso t v) =ᵐ[volume] fun y => lineRep v (t,y) :=
  Filter.EventuallyEq.symm (lineRep_slice v t)

private theorem freeIso_ae (t : ℝ) (W : H) :
    ⇑(freeIso t W) =ᵐ[volume] fun p => U W (t,p) :=
  (Lp.coeFn_compMeasurePreserving (flow t W) coord_volume).trans (U_slice t W).symm

theorem free_spatial_finite (W : H) :
    ∀ᵐ t ∂volume, Integrable (fun p => ‖U W (t,p)‖^2)
      ((volume : Measure Plane).prod (volume : Measure ℝ)) := by
  refine Filter.Eventually.of_forall fun t => ?_
  have hm := Lp.memLp (freeIso t W)
  refine ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).congr ?_
  filter_upwards [freeIso_ae t W] with p hp
  exact congrArg (fun z : ℂ => ‖z‖^2) hp

theorem free_rank (g : PlaneH) (v : LineH) :
    U (separatedInput g v) =ᵐ[volume]
      fun z => planeRep g (z.1,z.2.1) * lineRep v (z.1,z.2.2) := by
  have hm : Measurable (fun z : ℝ × Lens.Space =>
      planeRep g (z.1,z.2.1) * lineRep v (z.1,z.2.2)) :=
    ((planeRep_measurable g).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((lineRep_measurable v).comp (measurable_fst.prodMk measurable_snd.snd))
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_U _) hm)).mpr
  exact Filter.Eventually.of_forall fun t => flow_factor_rep t g v

variable {F : H} {ι : Type} (d : Decomposition F ι) {c : Unit ⊕ ι → ℝ} {W : H}

private theorem free_series
    (hs : HasSum (fun i => (c i:ℂ) • separatedInput (d.g i) (d.v i)) W) (t : ℝ) :
    HasSum (fun i => (c i:ℂ) • tensor (freePlaneIso t (d.g i)) (freeLineIso t (d.v i)))
      (freeIso t W) := by
  refine (hs.map (freeIso t) (freeIso t).continuous).congr_fun ?_
  intro i
  rw [Function.comp_apply,map_smul]
  congr 1
  apply Lp.ext
  change ∀ᵐ x ∂((volume : Measure Plane).prod (volume : Measure ℝ)), _ = _
  filter_upwards [tensor_ae (freePlaneIso t (d.g i)) (freeLineIso t (d.v i)),
    Measure.quasiMeasurePreserving_fst.ae (freePlaneIso_ae t (d.g i)),
    Measure.quasiMeasurePreserving_snd.ae (freeLineIso_ae t (d.v i)),
    freeIso_ae t (separatedInput (d.g i) (d.v i)), flow_factor_rep t (d.g i) (d.v i)]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅]

variable [Countable ι]

theorem free_plane_marginal (hc : Summable fun i => c i ^ 2)
    (hs : HasSum (fun i => (c i:ℂ) • separatedInput (d.g i) (d.v i)) W) :
    ∀ᵐ t ∂volume, ∀ᵐ x ∂(volume : Measure Plane), (∫ y, ‖U W (t,x,y)‖^2) ≤
      ∑' i, c i^2 * ‖planeRep (d.g i) (t,x)‖^2 := by
  refine Filter.Eventually.of_forall fun t => ?_
  have ha : Summable fun i => c i^2 * ‖freePlaneIso t (d.g i)‖^2 := by
    simpa only [LinearIsometry.norm_map,d.plane.norm_eq_one,one_pow,mul_one] using hc
  exact section_contraction_rep_other (μ := volume) (ν := volume)
    (a := c) (u := fun i => freePlaneIso t (d.g i)) (B := (freeLineIso t).toContinuousLinearMap)
    (R := freeIso t W) (r := fun p => U W (t,p))
    (e := fun i x => planeRep (d.g i) (t,x))
    d.line (fun v => ((freeLineIso t).norm_map v).le) ha (d.free_series hs t)
    (freeIso_ae t W) (fun i => freePlaneIso_ae t _)

theorem free_line_marginal (hc : Summable fun i => c i ^ 2)
    (hs : HasSum (fun i => (c i:ℂ) • separatedInput (d.g i) (d.v i)) W) :
    ∀ᵐ t ∂volume, ∀ᵐ y ∂(volume : Measure ℝ), (∫ x, ‖U W (t,x,y)‖^2) ≤
      ∑' i, c i^2 * ‖lineRep (d.v i) (t,y)‖^2 := by
  refine Filter.Eventually.of_forall fun t => ?_
  have ha : Summable fun i => c i^2 * ‖freeLineIso t (d.v i)‖^2 := by
    simpa only [LinearIsometry.norm_map,d.line.norm_eq_one,one_pow,mul_one] using hc
  exact section_contraction_rep (μ := volume) (ν := volume)
    (a := c) (v := fun i => freeLineIso t (d.v i)) (A := (freePlaneIso t).toContinuousLinearMap)
    (R := freeIso t W) (r := fun p => U W (t,p))
    (w := fun i y => lineRep (d.v i) (t,y))
    d.plane (fun g => ((freePlaneIso t).norm_map g).le) ha (d.free_series hs t)
    (freeIso_ae t W) (fun i => freeLineIso_ae t _)

end Strichartz.Free.Decomposition
