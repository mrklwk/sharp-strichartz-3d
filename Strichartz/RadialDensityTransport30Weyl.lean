module

public import Strichartz.RadialDensityTransport30Sets
import all Strichartz.RadialDensityTransport30Sets

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Translation and boost preserve each physical radial density; a
common free-time shift translates their time set. -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.RadialCovariance

theorem planeFourth_weyl (y p : Plane₂) (t : ℝ) (f : PlaneH) :
    planeFourth (weyl y p f) t=planeFourth f t := by
  calc
    _ = ∫ x, ‖planeFlow t f (x-(y+(2*t) • p))‖^4 := by
      apply integral_congr_ae
      filter_upwards [plane_weyl_flow_norm y p t f] with x hx
      rw [hx]
    _ = _ := integral_sub_right_eq_self (μ:=volume) (fun x : Plane₂ => ‖planeFlow t f x‖^4) (y+(2*t) • p)

theorem lineSixth_weyl (y p t : ℝ) (f : LineH) :
    lineSixth (weyl y p f) t=lineSixth f t := by
  calc
    _ = ∫ x, ‖lineFlow t f (x-(y+2*t*p))‖^6 := by
      apply integral_congr_ae
      filter_upwards [line_weyl_flow_norm y p t f] with x hx
      rw [hx]
    _ = _ := integral_sub_right_eq_self (μ:=volume) (fun x : ℝ => ‖lineFlow t f x‖^6) (y+2*t*p)

theorem lineTenth_weyl (y p t : ℝ) (f : LineH) :
    lineTenth (weyl y p f) t=lineTenth f t := by
  unfold lineTenth
  congr 1
  calc
    _ = ∫ x, ‖lineFlow t f (x-(y+2*t*p))‖^(10/3:ℝ) := by
      apply integral_congr_ae
      filter_upwards [line_weyl_flow_norm y p t f] with x hx
      rw [hx]
    _ = _ := integral_sub_right_eq_self (μ:=volume) (fun x : ℝ => ‖lineFlow t f x‖^(10/3:ℝ)) (y+2*t*p)

theorem planeFourth_time (τ t : ℝ) (f : PlaneH) :
    planeFourth (planeFlow τ f) t=planeFourth f (t+τ) := by
  have he : planeFlow t (planeFlow τ f)=planeFlow (t+τ) f := (DimFlow.flow_add t τ f).symm
  simp only [planeFourth,he]

theorem lineSixth_time (τ t : ℝ) (f : LineH) :
    lineSixth (lineFlow τ f) t=lineSixth f (t+τ) := by
  have he : lineFlow t (lineFlow τ f)=lineFlow (t+τ) f := (DimFlow.flow_add t τ f).symm
  simp only [lineSixth,he]

theorem lineTenth_time (τ t : ℝ) (f : LineH) :
    lineTenth (lineFlow τ f) t=lineTenth f (t+τ) := by
  have he : lineFlow t (lineFlow τ f)=lineFlow (t+τ) f := (DimFlow.flow_add t τ f).symm
  simp only [lineTenth,he]

def shiftedSet (τ : ℝ) (A : Set ℝ) : Set ℝ := (fun t => t+τ) '' A

theorem shiftedSet_eq_preimage (τ : ℝ) (A : Set ℝ) :
    shiftedSet τ A=(fun t => t-τ) ⁻¹' A := by
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    simpa only [mem_preimage,add_sub_cancel_right] using hs
  · intro ht
    exact ⟨t-τ,ht,sub_add_cancel t τ⟩

theorem shiftedSet_measurable {τ : ℝ} {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (shiftedSet τ A) := by
  rw [shiftedSet_eq_preimage]
  exact hA.preimage (measurable_id.sub_const τ)

theorem integral_time_shift {τ : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (f : ℝ → ℝ) :
    (∫ t in A,f (t+τ))=∫ s in shiftedSet τ A,f s := by
  have hd (t : ℝ) (_ : t∈A) := ((hasDerivAt_id t).add_const τ).hasDerivWithinAt (s:=A)
  have hi : InjOn (fun t : ℝ => t+τ) A := fun _ _ _ _ h => add_right_cancel h
  have hh := integral_image_eq_integral_abs_deriv_smul hA hd hi f
  simpa only [shiftedSet,abs_one,one_smul,id_eq] using hh.symm

end Strichartz.Free.RadialCovariance
