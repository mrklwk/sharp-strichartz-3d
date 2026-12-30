module

public import Strichartz.PlanarMixedFinite
import all Strichartz.PlanarMixedFinite
public import Strichartz.MixedEnvelope
import all Strichartz.MixedEnvelope

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact first variation of the actual planar mixed moment for
arbitrary L² inputs. All integrability hypotheses are discharged here. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.LineScalar
open Lens Variational MixedDerivative
set_option maxHeartbeats 1600000

def variationDensity (p q : PlaneH) (t : ℝ) :=
  √(Strichartz.mass volume (fun x => planeRep p (t,x))) *
    ∫ x, ‖planeRep p (t,x)‖^(4/3:ℝ)*(star (planeRep p (t,x))*planeRep q (t,x)).re

def firstVariation (p q : PlaneH) := (∫ t, variationDensity p q t)/constant

theorem plane_affine_ae (p q : PlaneH) (r : ℝ) :
    planeRep (p+(r:ℂ) • q)=ᵐ[volume] fun z => planeRep p z+r • planeRep q z := by
  filter_upwards [planeRep_add p ((r:ℂ) • q),planeRep_smul (r:ℂ) q] with z ha hs
  rw [ha,hs,Complex.real_smul]

theorem moment_affine (p q : PlaneH) (r : ℝ) :
    moment (p+(r:ℂ) • q)=mixed (μ:=volume) (ν:=volume) (planeRep p) (planeRep q) r/constant := by
  rw [moment_integral]
  congr 1
  apply integral_congr_ae
  have h := plane_affine_ae p q r
  rw [Measure.volume_eq_prod] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht
  unfold density sectionMass spatial Strichartz.mass
  congr 1
  exact integral_congr_ae (ht.mono fun x hx => congrArg (fun a:ℂ => ‖a‖^(10/3:ℝ)) hx)

theorem mixed_slope_zero (p q : PlaneH) (t : ℝ) :
    (3/2:ℝ)*(sectionMass (ν:=volume) (planeRep p) (planeRep q) 0 t)^(1/2:ℝ)*
      sectionSlope (ν:=volume) (planeRep p) (planeRep q) 0 t=5*variationDensity p q t := by
  simp only [sectionMass,sectionSlope,spatial,MixedDerivative.slope,Complex.real_smul,Complex.ofReal_zero,zero_mul,add_zero]
  simp_rw [mul_assoc (10/3:ℝ)]
  rw [integral_const_mul]
  unfold variationDensity Strichartz.mass
  rw [Real.sqrt_eq_rpow]
  ring

theorem mixed_derivative_actual (p q : PlaneH) :
    Integrable (variationDensity p q) ∧
    HasDerivAt (fun r:ℝ => moment (p+(r:ℂ) • q)) (5*firstVariation p q) 0 := by
  obtain ⟨he,hE⟩ := mixed_envelope_integrable (planeRep_measurable p) (planeRep_measurable q)
    (spatial_integrable_ae p) (spatial_integrable_ae q) (density_integrable p) (density_integrable q)
  obtain ⟨hi,hd⟩ := mixed_deriv_zero (planeRep_measurable p) (planeRep_measurable q) he hE
  simp_rw [mixed_slope_zero] at hi hd
  have hiv : Integrable (variationDensity p q) := by
    have h := hi.const_mul (1/5:ℝ)
    convert h using 1
    ext t
    ring
  refine ⟨hiv,?_⟩
  have hh := hd.div_const constant
  rw [integral_const_mul] at hh
  convert hh using 1
  · ext r
    exact moment_affine p q r
  · unfold firstVariation
    ring

theorem variation_integrable (p q : PlaneH) : Integrable (variationDensity p q) :=
  (mixed_derivative_actual p q).1

theorem moment_deriv_zero (p q : PlaneH) :
    HasDerivAt (fun r:ℝ => moment (p+(r:ℂ) • q)) (5*firstVariation p q) 0 :=
  (mixed_derivative_actual p q).2

theorem moment_deriv (p q : PlaneH) (r : ℝ) :
    HasDerivAt (fun s:ℝ => moment (p+(s:ℂ) • q)) (5*firstVariation (p+(r:ℂ) • q) q) r := by
  have h := (moment_deriv_zero (p+(r:ℂ) • q) q).comp_of_eq r
    ((hasDerivAt_id r).sub_const r) (by simp)
  simp only [mul_one] at h
  convert h using 1
  ext s
  dsimp only [Function.comp_def,id_eq]
  rw [Complex.ofReal_sub,sub_smul]
  congr 1
  abel

theorem firstVariation_self (p : PlaneH) : firstVariation p p=moment p := by
  rw [firstVariation,moment_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  unfold variationDensity density
  have he (x:Plane) :
      ‖planeRep p (t,x)‖^(4/3:ℝ)*(star (planeRep p (t,x))*planeRep p (t,x)).re=
        ‖planeRep p (t,x)‖^(10/3:ℝ) := by
    rw [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,
      ← Real.rpow_add_natCast' (norm_nonneg _) (by norm_num : (4/3:ℝ)+(2:ℕ)≠0)]
    norm_num
  rw [integral_congr_ae (.of_forall he)]
  change √(Strichartz.mass volume (fun x => planeRep p (t,x)))*
    Strichartz.mass volume (fun x => planeRep p (t,x))=_
  have hn : 0 ≤ Strichartz.mass volume (fun x => planeRep p (t,x)) := integral_nonneg fun _ => by positivity
  rw [Real.sqrt_eq_rpow,← Real.rpow_add_one' hn (by norm_num : (1/2:ℝ)+1≠0)]
  norm_num

end Strichartz.Free.LineScalar
