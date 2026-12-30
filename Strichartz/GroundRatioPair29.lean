module

public import Strichartz.GroundRatioIntegrable29
import all Strichartz.GroundRatioIntegrable29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens
open Strichartz.SpectralNextPlaneLimit
set_option maxHeartbeats 1500000

theorem spatial_integral_complex (f : Space → ℂ) :
    (∫ x,f x ∂spatialLaw)=∫ x,(spatialDensity x:ℂ)*f x := by
  rw [spatialLaw,integral_withDensity_eq_integral_toReal_smul
    spatial_density_measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (spatial_density_pos _).le]
  apply integral_congr_ae
  filter_upwards with x
  exact Complex.real_smul

theorem point_integral_complex {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) (f : Space → ℂ) :
    (∫ x,f (point a c d t x))=((nu a t)^2:ℂ)*∫ x,f x := by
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
      simp only [Space,Lens.Plane,Module.finrank_prod,Module.finrank_self,Complex.real_smul,
        Nat.reduceAdd,Complex.ofReal_pow]

theorem density_pair_cancel {r : ℝ} (hr : 0<r) (x : Space) (G H K : ℂ)
    (hG : ‖G‖^2=(r^2/π)*exp (-x.1^2)*exp (-x.2^2)) :
    (spatialDensity x:ℂ)*conj (H/G)*(K/G)=
      ((5/(3*r^2):ℝ):ℂ)*↑(GaussianMoments.coordinate x.1*GaussianMoments.coordinate x.2)*conj H*K := by
  have hg : G≠0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : 2≠0)] at hG
    have hp : 0<(r^2/π)*exp (-x.1^2)*exp (-x.2^2) := by positivity
    linarith
  have hw : spatialDensity x=(5/(3*r^2))*(GaussianMoments.coordinate x.1*
      GaussianMoments.coordinate x.2)*‖G‖^2 := by
    rw [hG]
    unfold spatialDensity GaussianMoments.coordinate
    have he₁ : exp (-(2/3:ℝ)*x.1^2)*exp (-x.1^2)=exp (-(5/3:ℝ)*x.1^2) := by
      rw [←exp_add]
      congr 1
      ring
    have he₂ : exp (-(2/3:ℝ)*x.2^2)*exp (-x.2^2)=exp (-(5/3:ℝ)*x.2^2) := by
      rw [←exp_add]
      congr 1
      ring
    calc
      _ = (5/(3*π))*(exp (-(2/3:ℝ)*x.1^2)*exp (-x.1^2))*
          (exp (-(2/3:ℝ)*x.2^2)*exp (-x.2^2)) := by rw [he₁,he₂]
      _ = _ := by field_simp
  rw [hw]
  push_cast
  rw [←Complex.conj_mul',map_div₀]
  have hcg : conj G≠0 := by simpa using hg
  field_simp [hg,hcg]
  <;> ring

theorem point_movingValue {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) (x : Space) :
    movingValue a c d t (point a c d t x)=
      GaussianMoments.coordinate x.1*GaussianMoments.coordinate x.2 := by
  simp only [movingValue,movingWeight,Polynomial.eval_X,point,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul,add_sub_cancel_right]
  rw [←mul_assoc,mul_inv_cancel₀ (nu_pos ha t).ne',one_mul,
    ←mul_assoc,mul_inv_cancel₀ (nu_pos ha t).ne',one_mul]

theorem source_pair {a : ℂ} (ha : 0<a.re) (c d : ℂ) (f g : PlaneH) (t : ℝ) :
    (∫ x,conj (sourceRatio ha c d f (t,x))*sourceRatio ha c d g (t,x) ∂spatialLaw)=
      (5/3:ℂ)*movingForm a c d t f g := by
  rw [spatial_integral_complex]
  calc
    _ = ∫ x : Space,((5/(3*(nu a t)^2):ℝ):ℂ)*
        ((movingValue a c d t (point a c d t x):ℂ)*
          conj (planeRep f (t,point a c d t x))*planeRep g (t,point a c d t x)) := by
      apply integral_congr_ae
      filter_upwards [point_ground_sq ha c d t] with x hx
      rw [point_movingValue ha]
      simpa only [sourceRatio, mul_assoc] using density_pair_cancel (nu_pos ha t) x
        (planeRep (shiftedBasis ha c d (0,0)) (t,point a c d t x))
        (planeRep f (t,point a c d t x)) (planeRep g (t,point a c d t x)) hx
    _ = _ := by
      erw [integral_const_mul,point_integral_complex ha c d t
        (fun x => (movingValue a c d t x:ℂ)*conj (planeRep f (t,x))*planeRep g (t,x)),
        ←moving_form_integral]
      have hn : (nu a t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (nu_pos ha t).ne'
      push_cast
      field_simp

end Strichartz.LineVariation.GaussianRatio
