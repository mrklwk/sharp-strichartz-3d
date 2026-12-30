module

public import Strichartz.RadialDensityTransport30
import all Strichartz.RadialDensityTransport30
public import Strichartz.RadialCovariance30WeylPlane
import all Strichartz.RadialCovariance30WeylPlane

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! One physical time set transports all three radial densities. -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.RadialCovariance

def transportedSet (κ : ℝ) (A : Set ℝ) : Set ℝ := newTime κ '' (A∩timeDomain κ)

theorem transportedSet_measurable {κ : ℝ} {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (transportedSet κ A) :=
  newTime_image_measurable (hA.inter (timeDomain_measurable κ)) inter_subset_right

theorem transportedSet_mem {κ t : ℝ} {A : Set ℝ} :
    t∈transportedSet κ A ↔ t∈timeDomain (-κ) ∧ newTime (-κ) t∈A := by
  rw [transportedSet,newTime_image inter_subset_right]
  simp only [mem_inter_iff,mem_preimage]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · intro h
    exact ⟨h.1,h.2,by simpa only [neg_neg] using newTime_mapsTo (-κ) h.1⟩

theorem transportedSet_compl_ae (κ : ℝ) (A : Set ℝ) :
    transportedSet κ Aᶜ =ᵐ[volume] (transportedSet κ A)ᶜ := by
  filter_upwards [timeDomain_ae (-κ)] with t ht
  change t∈transportedSet κ Aᶜ ↔ t∈(transportedSet κ A)ᶜ
  simp only [transportedSet_mem,ht,true_and,mem_compl_iff]

theorem integral_transport {κ : ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (f g : ℝ → ℝ) (he : ∀t,timeDenom κ t≠0 → f t=(timeDenom κ t)⁻¹^2*g (newTime κ t)) :
    (∫ t in A,f t)=∫ s in transportedSet κ A,g s := by
  have hm := hA.inter (timeDomain_measurable κ)
  have hset : (A∩timeDomain κ : Set ℝ) =ᵐ[volume] A := by
    filter_upwards [timeDomain_ae κ] with t ht
    change t∈A∩timeDomain κ ↔ t∈A
    simp only [mem_inter_iff,ht,and_true]
  calc
    _ = ∫ t in A∩timeDomain κ,f t := (setIntegral_congr_set hset).symm
    _ = ∫ t in A∩timeDomain κ,(timeDenom κ t)⁻¹^2*g (newTime κ t) :=
      setIntegral_congr_fun hm (fun t ht => he t ht.2)
    _ = _ := by
      symm
      simpa only [transportedSet,smul_eq_mul] using newTime_integral hm inter_subset_right g

theorem planeFourth_integral_chirp {κ : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (f : PlaneH) :
    (∫ t in A,planeFourth (chirp κ f) t)=∫ s in transportedSet κ A,planeFourth f s :=
  integral_transport hA _ _ (fun t ht => planeFourth_chirp κ t ht f)

theorem lineSixth_integral_chirp {κ : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (f : LineH) :
    (∫ t in A,lineSixth (chirp κ f) t)=∫ s in transportedSet κ A,lineSixth f s :=
  integral_transport hA _ _ (fun t ht => lineSixth_chirp κ t ht f)

theorem lineTenth_integral_chirp {κ : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (f : LineH) :
    (∫ t in A,lineTenth (chirp κ f) t)=∫ s in transportedSet κ A,lineTenth f s :=
  integral_transport hA _ _ (fun t ht => lineTenth_chirp κ t ht f)

end Strichartz.Free.RadialCovariance
