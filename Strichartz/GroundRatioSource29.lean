module

public import Strichartz.GroundRatioMoments29
import all Strichartz.GroundRatioMoments29
public import Strichartz.GroundFactor29
import all Strichartz.GroundFactor29
public import Strichartz.GroundSource28
import all Strichartz.GroundSource28

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact transport of the physical ground-source height to fixed
Gaussian probability coordinates. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens
open Strichartz.SpectralNextPlaneLimit
set_option maxHeartbeats 1500000

def groundCurve (P H : PlaneH) (z : ℝ) : PlaneH :=
  (√(1-z):ℂ) • P+(√z:ℂ) • H

def sourceAverage {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (s t : ℝ) : ℝ :=
  ∫ x,sourceIntegrand s (sourceRatio ha c d g (t,x)) ∂spatialLaw

theorem ground_curve_rep (P H : PlaneH) (z : ℝ) : ∀ᵐ t : ℝ ∂volume,∀ᵐ x : Space ∂volume,
    planeRep (groundCurve P H z) (t,x)=
      (√(1-z):ℂ)*planeRep P (t,x)+(√z:ℂ)*planeRep H (t,x) := by
  have hh : planeRep (groundCurve P H z)=ᵐ[volume] fun u =>
      (√(1-z):ℂ)*planeRep P u+(√z:ℂ)*planeRep H u := by
    filter_upwards [planeRep_add ((√(1-z):ℂ) • P) ((√z:ℂ) • H),
      planeRep_smul (√(1-z):ℂ) P,planeRep_smul (√z:ℂ) H] with u hu hP hH
    rw [groundCurve,hu,hP,hH]
  rw [Measure.volume_eq_prod] at hh
  exact Measure.ae_ae_of_ae_prod hh

theorem source_curve_density {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    {z : ℝ} (hz : 0≤z) (hz1 : z<1) : ∀ᵐ t : ℝ ∂volume,
    ratioScale (nu a t)*Free.LineScalar.groundSource
      (groundCurve (shiftedBasis ha c d (0,0)) g z) (shiftedBasis ha c d (0,0)) t=
    (1-z)^(7/6:ℝ)*sourceAverage ha c d g (z/(1-z)) t := by
  let P := shiftedBasis ha c d (0,0)
  filter_upwards [ground_curve_rep P g z] with t ht
  have hi : ∀ᵐ x : Space ∂volume,
      (ratioScale (nu a t)/(nu a t)^2)*
        (‖planeRep (groundCurve P g z) (t,point a c d t x)‖^(4/3:ℝ)*
          (conj (planeRep (groundCurve P g z) (t,point a c d t x))*
            planeRep P (t,point a c d t x)).re)=
      (1-z)^(7/6:ℝ)*spatialDensity x*
        sourceIntegrand (z/(1-z)) (sourceRatio ha c d g (t,x)) := by
    filter_upwards [QuasiMeasurePreserving.ae (point_qmp ha c d t) ht,point_ground_sq ha c d t,
      point_ground_ne ha c d t] with x hrep hsq hne
    rw [hrep]
    have hf := source_curve_factor hz hz1 (planeRep P (t,point a c d t x))
      (planeRep g (t,point a c d t x)) hne
    dsimp only at hf
    rw [hf]
    have hd := density_cancel (nu_pos ha t) x
      (planeRep P (t,point a c d t x)) (planeRep P (t,point a c d t x)) hsq
    rw [div_self hne,norm_one,Real.one_rpow,mul_one] at hd
    rw [hd]
    change (ratioScale (nu a t)/(nu a t)^2)*((1-z)^(7/6:ℝ)*
      ‖planeRep P (t,point a c d t x)‖^(10/3:ℝ)*_)=_
    simp only [sourceRatio,P]
    ring
  have he := integral_congr_ae hi
  rw [integral_const_mul,point_integral ha c d t
    (fun x => ‖planeRep (groundCurve P g z) (t,x)‖^(4/3:ℝ)*
      (conj (planeRep (groundCurve P g z) (t,x))*planeRep P (t,x)).re)] at he
  have hr : (∫ x : Space,(1-z)^(7/6:ℝ)*spatialDensity x*
      sourceIntegrand (z/(1-z)) (sourceRatio ha c d g (t,x)))=
      (1-z)^(7/6:ℝ)*sourceAverage ha c d g (z/(1-z)) t := by
    simp only [sourceAverage,spatial_integral,←mul_assoc,←integral_const_mul]
  rw [hr] at he
  convert he using 1
  unfold Free.LineScalar.groundSource
  field_simp [(nu_pos ha t).ne']
  rfl

end Strichartz.LineVariation.GaussianRatio
