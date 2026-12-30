module

public import Strichartz.RadialCovariance30Plane
import all Strichartz.RadialCovariance30Plane
public import Strichartz.RadialTimeTransport30
import all Strichartz.RadialTimeTransport30

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! All three moment densities acquire the same time Jacobian. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.RadialCovariance

def planeFourth (f : PlaneH) (t : ℝ) : ℝ := ∫ x, ‖planeFlow t f x‖^4
def lineSixth (f : LineH) (t : ℝ) : ℝ := ∫ x, ‖lineFlow t f x‖^6
def lineTenth (f : LineH) (t : ℝ) : ℝ := (∫ x, ‖lineFlow t f x‖^(10/3:ℝ))^3

theorem planeFourth_chirp (κ t : ℝ) (hd : timeDenom κ t≠0) (f : PlaneH) :
    planeFourth (chirp κ f) t=(timeDenom κ t)⁻¹^2*planeFourth f (newTime κ t) := by
  let r := (timeDenom κ t)⁻¹
  have hr : r≠0 := inv_ne_zero hd
  have he : planeFourth (chirp κ f) t=|r|^4*∫ x, ‖planeFlow (newTime κ t) f (r • x)‖^4 := by
    rw [planeFourth,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [plane_chirp_flow_norm κ t hd f] with x hx
    rw [hx,mul_pow]
  have hi := Measure.integral_comp_smul volume (fun x => ‖planeFlow (newTime κ t) f x‖^4) r
  simp only [smul_eq_mul,plane_dimension,abs_inv,abs_sq] at hi
  rw [he,hi]
  change |r|^4*((r^2)⁻¹*planeFourth f (newTime κ t))=r^2*planeFourth f (newTime κ t)
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq_abs]
  field_simp

theorem lineSixth_chirp (κ t : ℝ) (hd : timeDenom κ t≠0) (f : LineH) :
    lineSixth (chirp κ f) t=(timeDenom κ t)⁻¹^2*lineSixth f (newTime κ t) := by
  let r := (timeDenom κ t)⁻¹
  have hr : r≠0 := inv_ne_zero hd
  have he : lineSixth (chirp κ f) t=(√|r|)^6*∫ x, ‖lineFlow (newTime κ t) f (r*x)‖^6 := by
    rw [lineSixth,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [line_chirp_flow_norm κ t hd f] with x hx
    rw [hx,mul_pow]
  have hi := Measure.integral_comp_smul volume (fun x : ℝ => ‖lineFlow (newTime κ t) f x‖^6) r
  simp only [smul_eq_mul,Module.finrank_self,pow_one,abs_inv] at hi
  rw [he,hi,show (6:ℕ)=2*3 by rfl,pow_mul,Real.sq_sqrt (abs_nonneg _)]
  have hab : |r|≠0 := abs_ne_zero.mpr hr
  change |r|^3*(|r|⁻¹*lineSixth f (newTime κ t))=r^2*lineSixth f (newTime κ t)
  rw [←sq_abs r]
  field_simp

theorem lineTenth_chirp (κ t : ℝ) (hd : timeDenom κ t≠0) (f : LineH) :
    lineTenth (chirp κ f) t=(timeDenom κ t)⁻¹^2*lineTenth f (newTime κ t) := by
  let r := (timeDenom κ t)⁻¹
  have hr : r≠0 := inv_ne_zero hd
  have he : (∫ x, ‖lineFlow t (chirp κ f) x‖^(10/3:ℝ))=
      (√|r|)^(10/3:ℝ)*∫ x, ‖lineFlow (newTime κ t) f (r*x)‖^(10/3:ℝ) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [line_chirp_flow_norm κ t hd f] with x hx
    rw [hx,Real.mul_rpow (sqrt_nonneg _) (norm_nonneg _)]
  have hi := Measure.integral_comp_smul volume
    (fun x : ℝ => ‖lineFlow (newTime κ t) f x‖^(10/3:ℝ)) r
  simp only [smul_eq_mul,Module.finrank_self,pow_one,abs_inv] at hi
  unfold lineTenth
  rw [he,hi,mul_pow,mul_pow,←Real.rpow_mul_natCast (sqrt_nonneg _),
    show (10/3:ℝ)*(3:ℕ)=(10:ℕ) by norm_num,Real.rpow_natCast,
    show (10:ℕ)=2*5 by rfl,pow_mul,Real.sq_sqrt (abs_nonneg _)]
  have hab : |r|≠0 := abs_ne_zero.mpr hr
  change |r|^5*(|r|⁻¹^3*_)=r^2*_
  rw [←sq_abs r]
  field_simp

end Strichartz.Free.RadialCovariance
