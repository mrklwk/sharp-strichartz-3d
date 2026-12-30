module

public import Strichartz.GroundRatioBase29
import all Strichartz.GroundRatioBase29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact Gaussian denominator and spatial higher-moment cancellation. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens
open Strichartz.SpectralNextPlaneLimit
set_option maxHeartbeats 1400000

variable {a : ℂ} (ha : 0<a.re) (c d : ℂ)

theorem line_ground_rep_sq (t : ℝ) : ∀ᵐ x : ℝ ∂volume,
    ‖lineRep (shifted ha c 0) (t,x)‖^2=
      nu a t/√π*exp (-(nu a t)^2*(x-center a c t)^2) := by
  filter_upwards [lineRep_slice (shifted ha c 0) t,flow_ground_sq ha c t] with x hx hg
  rw [hx]
  simpa only [shifted_zero,shift_zero] using hg

theorem plane_ground_rep_sq (t : ℝ) : ∀ᵐ x : Space ∂volume,
    ‖planeRep (shiftedBasis ha c d (0,0)) (t,x)‖^2=
      (nu a t)^2/π*exp (-(nu a t)^2*(x.1-center a c t)^2)*
        exp (-(nu a t)^2*(x.2-center a d t)^2) := by
  have hxy : ∀ᵐ x : Space ∂volume,
      ‖lineRep (shifted ha c 0) (t,x.1)‖^2=
        nu a t/√π*exp (-(nu a t)^2*(x.1-center a c t)^2) ∧
      ‖lineRep (shifted ha d 0) (t,x.2)‖^2=
        nu a t/√π*exp (-(nu a t)^2*(x.2-center a d t)^2) := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (line_ground_rep_sq ha c t),
      Measure.quasiMeasurePreserving_snd.ae (line_ground_rep_sq ha d t)] with x hx hy
    exact ⟨hx,hy⟩
  filter_upwards [hxy,Cube.flow_factor_rep t (shifted ha c 0) (shifted ha d 0)] with x hx hp
  simp only [shiftedBasis,pairBasis_apply,hp,norm_mul,mul_pow,hx.1,hx.2]
  have hπ := Real.sq_sqrt pi_pos.le
  field_simp
  nlinarith only [hπ]

theorem point_ground_sq (t : ℝ) : ∀ᵐ x : Space ∂volume,
    ‖planeRep (shiftedBasis ha c d (0,0)) (t,point a c d t x)‖^2=
      ((nu a t)^2/π)*exp (-x.1^2)*exp (-x.2^2) := by
  filter_upwards [Measure.QuasiMeasurePreserving.ae (point_qmp ha c d t) (plane_ground_rep_sq ha c d t)] with x hx
  rw [hx]
  simp only [point,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul,add_sub_cancel_right,mul_pow,←mul_assoc]
  have hr := (nu_pos ha t).ne'
  field_simp

theorem point_ground_ne (t : ℝ) : ∀ᵐ x : Space ∂volume,
    planeRep (shiftedBasis ha c d (0,0)) (t,point a c d t x)≠0 := by
  filter_upwards [point_ground_sq ha c d t] with x hx
  intro hz
  rw [hz,norm_zero,zero_pow (by decide : 2≠0)] at hx
  have hp : 0<((nu a t)^2/π)*exp (-x.1^2)*exp (-x.2^2) := by
    have hr := nu_pos ha t
    positivity
  linarith

def ratioScale (r : ℝ) : ℝ := (5/3:ℝ)*(r^2/π)^(-2/3:ℝ)

theorem ratio_scale_pos {r : ℝ} (hr : 0<r) : 0<ratioScale r := by
  unfold ratioScale
  positivity

theorem density_cancel {r : ℝ} (hr : 0<r) (x : Space) (G H : ℂ)
    (hG : ‖G‖^2=(r^2/π)*exp (-x.1^2)*exp (-x.2^2)) :
    spatialDensity x*‖H/G‖^(10/3:ℝ)=
      (ratioScale r/r^2)*‖H‖^(10/3:ℝ) := by
  have hg : 0<‖G‖ := by
    have hp : 0<(r^2/π)*exp (-x.1^2)*exp (-x.2^2) := by positivity
    nlinarith [norm_nonneg G]
  have hpow : ‖G‖^(10/3:ℝ)=(r^2/π)^(5/3:ℝ)*
      exp (-(5/3:ℝ)*x.1^2)*exp (-(5/3:ℝ)*x.2^2) := by
    calc
      _ = (‖G‖^2)^(5/3:ℝ) := by
        rw [←Real.rpow_natCast ‖G‖ 2,←Real.rpow_mul hg.le]
        norm_num
      _ = _ := by
        rw [hG,Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        simp only [←Real.exp_mul]
        ring_nf
  have hu : 0<r^2/π := by positivity
  have hpower : (r^2/π)^(-2/3:ℝ)*(r^2/π)^(5/3:ℝ)=r^2/π := by
    rw [←Real.rpow_add hu]
    norm_num
  rw [norm_div,Real.div_rpow (norm_nonneg H) hg.le,hpow,spatialDensity,ratioScale]
  have hE₁ := (exp_pos (-(5/3:ℝ)*x.1^2)).ne'
  have hE₂ := (exp_pos (-(5/3:ℝ)*x.2^2)).ne'
  have hU := (Real.rpow_pos_of_pos hu (5/3:ℝ)).ne'
  field_simp
  field_simp at hpower
  linear_combination -‖H‖^(10/3:ℝ)*hpower

theorem source_higher_spatial (g : PlaneH) (t : ℝ) :
    (∫ x,‖sourceRatio ha c d g (t,x)‖^(10/3:ℝ) ∂spatialLaw)=
      ratioScale (nu a t)*∫ x : Space,‖planeRep g (t,x)‖^(10/3:ℝ) := by
  rw [spatial_integral]
  calc
    _ = ∫ x : Space,(ratioScale (nu a t)/(nu a t)^2)*
        ‖planeRep g (t,point a c d t x)‖^(10/3:ℝ) := by
      apply integral_congr_ae
      filter_upwards [point_ground_sq ha c d t] with x hx
      exact density_cancel (nu_pos ha t) x _ _ hx
    _ = _ := by
      rw [integral_const_mul,point_integral ha c d t (fun x => ‖planeRep g (t,x)‖^(10/3:ℝ))]
      field_simp [(nu_pos ha t).ne']

end Strichartz.LineVariation.GaussianRatio
