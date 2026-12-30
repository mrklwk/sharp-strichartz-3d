module

public import Strichartz.GroundRatioSource29
import all Strichartz.GroundRatioSource29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The physical source height and the probability-normalized source
height agree with exactly the required seven-sixths scale. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens
open Strichartz.SpectralNextPlaneLimit
set_option maxHeartbeats 1400000

theorem positive_source_scale {k B μ S Q : ℝ} (hk : 0<k) (hB : 0<B)
    (hscale : constant*μ*k^(3/2:ℝ)=1) (hsource : k*S=B*Q) :
    (max S 0)^(3/2:ℝ)/constant=μ*B^(3/2:ℝ)*(max Q 0)^(3/2:ℝ) := by
  have he : k*max S 0=B*max Q 0 := by
    by_cases hs : 0≤S
    · have hq : 0≤Q := by nlinarith
      rw [max_eq_left hs,max_eq_left hq]
      exact hsource
    · have hq : Q≤0 := by nlinarith
      rw [max_eq_right (le_of_not_ge hs),max_eq_right hq,mul_zero,mul_zero]
  have hp := congrArg (fun x : ℝ => x^(3/2:ℝ)) he
  rw [Real.mul_rpow hk.le (le_max_right _ _),Real.mul_rpow hB.le (le_max_right _ _)] at hp
  field_simp [constant_pos.ne']
  linear_combination -(max S 0)^(3/2:ℝ)*hscale+constant*μ*hp

theorem source_height {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    {z : ℝ} (hz : 0≤z) (hz1 : z<1) :
    Free.LineScalar.sourceHeight (groundCurve (shiftedBasis ha c d (0,0)) g z)
      (shiftedBasis ha c d (0,0))=
    (1-z)^(7/6:ℝ)*
      (∫ t,(max (sourceAverage ha c d g (z/(1-z)) t) 0)^(3/2:ℝ) ∂timeLaw ha)^(2/3:ℝ) := by
  let P := shiftedBasis ha c d (0,0)
  let B : ℝ := (1-z)^(7/6:ℝ)
  have hB : 0<B := Real.rpow_pos_of_pos (sub_pos.mpr hz1) _
  have he : (∫ t : ℝ,(max (Free.LineScalar.groundSource (groundCurve P g z) P t) 0)^(3/2:ℝ))/constant=
      B^(3/2:ℝ)*∫ t,(max (sourceAverage ha c d g (z/(1-z)) t) 0)^(3/2:ℝ) ∂timeLaw ha := by
    rw [←integral_div,time_integral,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [source_curve_density ha c d g hz hz1] with t ht
    have hc := time_scale_cancel (nu_pos ha t)
    rw [←gaussian_time_scale ha t] at hc
    have hx := positive_source_scale (ratio_scale_pos (nu_pos ha t)) hB hc ht
    dsimp only [B] at hx ⊢
    convert hx using 1 <;> ring
  unfold Free.LineScalar.sourceHeight
  rw [he,Real.mul_rpow (Real.rpow_nonneg hB.le _)
    (integral_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) _),←Real.rpow_mul hB.le]
  norm_num only [show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one]
  rfl

end Strichartz.LineVariation.GaussianRatio
