module

public import Strichartz.SmoothYoung
import all Strichartz.SmoothYoung
public import Strichartz.SmoothFreeSeries
import all Strichartz.SmoothFreeSeries
public import Strichartz.SmoothFreeMarginal
import all Strichartz.SmoothFreeMarginal
public import Strichartz.SmoothFreeMoments
import all Strichartz.SmoothFreeMoments

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The quadratic estimate for the full, unsmoothed Schmidt expansion

The inner vector of the quadratic term is a single reweighted series.
Using its marginals directly avoids separating the cross terms.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped Classical
namespace Strichartz.Free
open Lens Variational SmoothMax
namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

def planeDensity (z : ℝ × Plane) := 4*‖planeRep (d.g o₁) z‖^2
def lineDensity (z : ℝ × ℝ) := (2*√3)*‖lineRep (d.v o₁) z‖^4

theorem product_young :
    ∀ᵐ z ∂volume, ‖U d.G z‖^(4/3:ℝ) ≤ value J * (112867/300000) *
        (2*d.planeDensity (z.1,z.2.1) + d.lineDensity (z.1,z.2.2)) := by
  filter_upwards [free_rank (d.g o₁) (d.v o₁)] with z hz
  rw [G,hz]
  exact free_young _ _

variable [Countable ι] {c : Unit ⊕ ι → ℝ} {W : H} {s : ℝ}
  (hc : Summable fun i => c i^2)
  (hs : HasSum (fun i => (c i:ℂ) • separatedInput (d.g i) (d.v i)) W)
include hc hs

theorem plane_weighted (h : HasSum (fun i => c i^2*d.X o₁ i) s) :
    Integrable (fun z => d.planeDensity (z.1,z.2.1) * ‖U W z‖^2) ∧
    (∫ z, d.planeDensity (z.1,z.2.1) * ‖U W z‖^2) ≤ s := by
  have hψ : Measurable d.planeDensity :=
    measurable_const.mul ((planeRep_measurable _).norm.pow_const (2:ℕ))
  exact Space.integrate_section_le (modes := fun i t x => planeRep (d.g i) (t,x))
    (w := fun i => c i^2) (b := d.X o₁)
    hψ (fun z => by unfold planeDensity; positivity)
    (measurable_U W) (free_spatial_finite W) (fun _ => sq_nonneg _)
    (d.free_plane_marginal hc hs) (fun i => (d.free_fourth i).1) (fun i => (d.free_fourth i).2) h

theorem line_weighted (h : HasSum (fun i => c i^2*(if i = o₁ then 1 else (1/3:ℝ))) s) :
    Integrable (fun z => d.lineDensity (z.1,z.2.2) * ‖U W z‖^2) ∧
    (∫ z, d.lineDensity (z.1,z.2.2) * ‖U W z‖^2) ≤ s := by
  let P := fun z : ℝ × ℝ × Plane => U W (z.1,z.2.2,z.2.1)
  have hP : Measurable P := (measurable_U W).comp
    (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have hψ : Measurable d.lineDensity :=
    measurable_const.mul ((lineRep_measurable _).norm.pow_const (4:ℕ))
  have hf : ∀ᵐ θ ∂volume, Integrable (fun p => ‖P (θ,p)‖^2)
      ((volume : Measure ℝ).prod (volume : Measure Plane)) := by
    filter_upwards [free_spatial_finite W] with θ hθ
    exact Measure.measurePreserving_swap.integrable_comp_of_integrable hθ
  have hm := Space.integrate_section_le (modes := fun i t y => lineRep (d.v i) (t,y))
    (w := fun i => c i^2) (b := fun i => if i = o₁ then 1 else (1/3:ℝ))
    hψ (fun z => by unfold lineDensity; positivity) hP hf (fun _ => sq_nonneg _)
    (d.free_line_marginal hc hs) (fun i => (d.free_sixth i).1) (fun i => (d.free_sixth i).2) h
  let e := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.prodComm (α := Plane) (β := ℝ))
  have hp : MeasurePreserving e volume (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  exact ⟨hp.integrable_comp_of_integrable hm.1,(hp.integral_comp' _).trans_le hm.2⟩

omit hc hs in
theorem quadratic_bound [Nonempty ι] : d.quadraticEstimate := by
  let k := Schmidt.j d.t*Schmidt.R d.t
  let W := k • d.G + d.t • d.R
  obtain ⟨r,hr,hw,hp,hl⟩ := d.weighted_series k
  obtain ⟨ix,hx⟩ := d.plane_weighted hr hw hp
  obtain ⟨iy,hy⟩ := d.line_weighted hr hw hl
  have h := quadratic_from_moments (G := d.G) (W := W)
    (X := fun z => d.planeDensity (z.1,z.2.1)) (Y := fun z => d.lineDensity (z.1,z.2.2))
    d.product_young ix iy hx hy
  unfold quadraticEstimate Schmidt.quad
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.trans (le_of_eq ?_))
  · filter_upwards [linear_U k d.t d.G d.R] with z hz
    dsimp only [W]
    rw [hz]
  · unfold Schmidt.last Schmidt.U k
    ring

end Decomposition
end Strichartz.Free
