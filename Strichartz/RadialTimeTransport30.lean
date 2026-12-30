module

public import Strichartz.RadialCovariance30Algebra
import all Strichartz.RadialCovariance30Algebra
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import all Mathlib.MeasureTheory.Function.JacobianOneDim

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Common physical-time transport for chirp covariance, including
measurable images across the deleted null pole. -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.RadialCovariance

def timeDomain (κ : ℝ) : Set ℝ := {t | timeDenom κ t≠0}

theorem timeDomain_measurable (κ : ℝ) : MeasurableSet (timeDomain κ) := by
  unfold timeDomain timeDenom
  measurability

theorem newTime_measurable (κ : ℝ) : Measurable (newTime κ) := by
  unfold newTime timeDenom
  fun_prop

theorem timeDenom_inverse {κ t : ℝ} (ht : timeDenom κ t≠0) :
    timeDenom (-κ) (newTime κ t)=(timeDenom κ t)⁻¹ := by
  simp only [newTime,timeDenom] at *
  field_simp
  ring

theorem newTime_inverse {κ t : ℝ} (ht : timeDenom κ t≠0) :
    newTime (-κ) (newTime κ t)=t := by
  rw [newTime,timeDenom_inverse ht]
  unfold newTime
  field_simp

theorem newTime_mapsTo (κ : ℝ) : MapsTo (newTime κ) (timeDomain κ) (timeDomain (-κ)) := by
  intro t ht
  change timeDenom (-κ) (newTime κ t)≠0
  rw [timeDenom_inverse ht]
  exact inv_ne_zero ht

theorem newTime_injOn (κ : ℝ) : InjOn (newTime κ) (timeDomain κ) := by
  intro s hs t ht h
  have hh := congrArg (newTime (-κ)) h
  simpa only [newTime_inverse hs,newTime_inverse ht] using hh

theorem newTime_image {κ : ℝ} {A : Set ℝ} (hA : A⊆timeDomain κ) :
    newTime κ '' A=timeDomain (-κ) ∩ newTime (-κ) ⁻¹' A := by
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨newTime_mapsTo κ (hA hs),by simpa only [mem_preimage,newTime_inverse (hA hs)] using hs⟩
  · rintro ⟨ht,hs⟩
    refine ⟨newTime (-κ) t,hs,?_⟩
    simpa only [neg_neg] using newTime_inverse ht

theorem newTime_image_measurable {κ : ℝ} {A : Set ℝ}
    (hAm : MeasurableSet A) (hA : A⊆timeDomain κ) : MeasurableSet (newTime κ '' A) := by
  rw [newTime_image hA]
  exact (timeDomain_measurable (-κ)).inter (hAm.preimage (newTime_measurable (-κ)))

theorem newTime_deriv {κ t : ℝ} (ht : timeDenom κ t≠0) :
    HasDerivAt (newTime κ) ((timeDenom κ t)⁻¹^2) t := by
  have hd : HasDerivAt (timeDenom κ) (2*κ) t := by
    change HasDerivAt (fun s : ℝ => 1+2*κ*s) (2*κ) t
    simpa only [timeDenom,mul_one,id_eq] using ((hasDerivAt_id t).const_mul (2*κ)).const_add 1
  have h : HasDerivAt (fun s : ℝ => s/timeDenom κ s)
      ((1*timeDenom κ t-t*(2*κ))/timeDenom κ t^2) t := by
    simpa only [Pi.div_def,id_eq] using (hasDerivAt_id t).div hd ht
  unfold newTime
  convert h using 1
  simp only [timeDenom]
  field_simp
  ring

theorem newTime_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : ℝ} {A : Set ℝ} (hAm : MeasurableSet A) (hA : A⊆timeDomain κ) (f : ℝ → E) :
    (∫ s in newTime κ '' A,f s)=
      ∫ t in A,(timeDenom κ t)⁻¹^2 • f (newTime κ t) := by
  have hd (t : ℝ) (ht : t∈A) := (newTime_deriv (hA ht)).hasDerivWithinAt (s:=A)
  rw [integral_image_eq_integral_abs_deriv_smul hAm hd ((newTime_injOn κ).mono hA)]
  simp only [abs_sq]

theorem newTime_integrableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : ℝ} {A : Set ℝ} (hAm : MeasurableSet A) (hA : A⊆timeDomain κ) (f : ℝ → E) :
    IntegrableOn f (newTime κ '' A) ↔
      IntegrableOn (fun t => (timeDenom κ t)⁻¹^2 • f (newTime κ t)) A := by
  have hd (t : ℝ) (ht : t∈A) := (newTime_deriv (hA ht)).hasDerivWithinAt (s:=A)
  have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul hAm hd
    ((newTime_injOn κ).mono hA) f
  simpa only [abs_sq] using hh

theorem timeDomain_ae (κ : ℝ) : ∀ᵐ t : ℝ ∂volume,t∈timeDomain κ := by
  by_cases hk : κ=0
  · subst κ
    simp [timeDomain,timeDenom]
  have hp : ∀ᵐ t : ℝ ∂volume,t≠-1/(2*κ) := by simp [ae_iff,measure_singleton]
  filter_upwards [hp] with t ht
  change 1+2*κ*t≠0
  intro h
  apply ht
  apply (eq_div_iff (mul_ne_zero (by norm_num) hk : 2*κ≠0)).mpr
  linarith only [h]

end Strichartz.Free.RadialCovariance
