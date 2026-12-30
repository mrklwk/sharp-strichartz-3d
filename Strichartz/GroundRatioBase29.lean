module

public import Strichartz.GroundHigherMoment29
import all Strichartz.GroundHigherMoment29
public import Strichartz.MultiplierNormalization
import all Strichartz.MultiplierNormalization
public import Strichartz.SpectralNextTwoTransport
import all Strichartz.SpectralNextTwoTransport
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Fixed probability coordinates for the actual Gaussian source ratio. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens

abbrev Space := Lens.Plane

def spatialDensity (x : Space) : ℝ :=
  (5/(3*π))*exp (-(5/3:ℝ)*x.1^2)*exp (-(5/3:ℝ)*x.2^2)

theorem spatial_density_pos (x : Space) : 0<spatialDensity x := by
  unfold spatialDensity
  positivity

theorem spatial_density_measurable : Measurable spatialDensity := by
  unfold spatialDensity
  fun_prop

theorem spatial_density_mass : (∫ x : Space,spatialDensity x)=1 := by
  rw [Measure.volume_eq_prod]
  simp only [spatialDensity,mul_assoc]
  rw [integral_const_mul]
  have he := integral_prod_mul (L:=ℝ) (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ))
    (fun x : ℝ => exp (-(5/3:ℝ)*x^2)) (fun x : ℝ => exp (-(5/3:ℝ)*x^2))
  rw [he,integral_gaussian]
  rw [←sq,Real.sq_sqrt (by positivity)]
  field_simp
  <;> ring

theorem spatial_density_integrable : Integrable spatialDensity :=
  Integrable.of_integral_ne_zero (spatial_density_mass.trans_ne one_ne_zero)

def spatialLaw : Measure Space := volume.withDensity (fun x => ENNReal.ofReal (spatialDensity x))

instance spatial_probability : IsProbabilityMeasure spatialLaw := by
  constructor
  rw [spatialLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal spatial_density_integrable
      (.of_forall fun x => (spatial_density_pos x).le),spatial_density_mass,ENNReal.ofReal_one]

def timeLaw {a : ℂ} (_ha : 0<a.re) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (OscTime.μ a t))

instance time_probability {a : ℂ} (ha : 0<a.re) : IsProbabilityMeasure (timeLaw ha) := by
  constructor
  rw [timeLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal (OscTime.μ_integrable ha)
      (.of_forall fun t => (OscTime.μ_pos ha t).le),OscTime.μ_mass ha,ENNReal.ofReal_one]

theorem spatial_integral (f : Space → ℝ) :
    (∫ x,f x ∂spatialLaw)=∫ x,spatialDensity x*f x := by
  rw [spatialLaw,integral_withDensity_eq_integral_toReal_smul
    spatial_density_measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (spatial_density_pos _).le,smul_eq_mul]

theorem time_integral {a : ℂ} (ha : 0<a.re) (f : ℝ → ℝ) :
    (∫ t,f t ∂timeLaw ha)=∫ t,OscTime.μ a t*f t := by
  rw [timeLaw,integral_withDensity_eq_integral_toReal_smul
    (OscTime.μ_cont ha).measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (OscTime.μ_pos ha _).le,smul_eq_mul]

def point (a c d : ℂ) (t : ℝ) (x : Space) : Space :=
  (nu a t)⁻¹ • x+(center a c t,center a d t)

def sourceRatio {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (z : ℝ × Space) : ℂ :=
  planeRep g (z.1,point a c d z.1 z.2)/
    planeRep (SpectralNextPlaneLimit.shiftedBasis ha c d (0,0)) (z.1,point a c d z.1 z.2)

theorem point_measurable {a : ℂ} (ha : 0<a.re) (c d : ℂ) :
    Measurable (fun z : ℝ × Space => point a c d z.1 z.2) := by
  unfold point nu Line.Fock.Basis.center denom
  fun_prop

theorem source_ratio_measurable {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) :
    Measurable (sourceRatio ha c d g) := by
  have h := measurable_fst.prodMk (point_measurable ha c d)
  exact ((planeRep_measurable g).comp h).div
    ((planeRep_measurable (SpectralNextPlaneLimit.shiftedBasis ha c d (0,0))).comp h)

theorem point_qmp {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) :
    Measure.QuasiMeasurePreserving (point a c d t) volume volume := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Space) := by
    unfold Space Lens.Plane
    rw [Measure.volume_eq_prod]
    infer_instance
  exact (quasiMeasurePreserving_add_right volume (center a c t,center a d t)).comp
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero (nu_pos ha t).ne'))

theorem point_integral {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) (f : Space → ℝ) :
    (∫ x,f (point a c d t x))=(nu a t)^2*∫ x,f x := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Space) := by
    unfold Space Lens.Plane
    rw [Measure.volume_eq_prod]
    infer_instance
  calc
    _ = (nu a t)^(Module.finrank ℝ Space) •
        ∫ x,f (x+(center a c t,center a d t)) :=
      Measure.integral_comp_inv_smul_of_nonneg volume
        (fun x : Space => f (x+(center a c t,center a d t))) (nu_pos ha t).le
    _ = _ := by
      rw [integral_add_right_eq_self]
      simp only [Space,Lens.Plane,Module.finrank_prod,Module.finrank_self,smul_eq_mul]

end Strichartz.LineVariation.GaussianRatio
