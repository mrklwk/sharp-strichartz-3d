module

public import Strichartz.RadialLineProfile
import all Strichartz.RadialLineProfile
public import Strichartz.RadialWitnessPlaneProfile
import all Strichartz.RadialWitnessPlaneProfile

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact pure-square contributions to the radial error norm. Summing
these terms first avoids a singular geometric remainder near the disk
boundary. -/
noncomputable section
open Real
namespace Strichartz.Free.Stability.SixProbe
namespace RadialScalar30

theorem square_lt_one {z : ℝ} (hz : |z|<1) : z^2<1 := by
  have h := pow_lt_pow_left₀ hz (abs_nonneg z) (by decide : 2≠0)
  simpa only [sq_abs,one_pow] using h

theorem plane_pure_square {z : ℝ} (hz : |z|<1) (k : ℝ) :
    HasSum (fun n : ℕ => (k*√(1-z^2)*z^(n+2))^2) (k^2*z^4) := by
  have hpos : 0<1-z^2 := sub_pos.mpr (square_lt_one hz)
  have hs := (hasSum_geometric_of_lt_one (sq_nonneg z) (square_lt_one hz)).mul_left
    (k^2*(1-z^2)*z^4)
  have hv : k^2*(1-z^2)*z^4*(1-z^2)⁻¹=k^2*z^4 := by
    field_simp
  rw [hv] at hs
  refine hs.congr_fun fun n => ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hpos.le,pow_add,mul_pow]
  rw [←pow_mul z n 2,mul_comm n 2,pow_mul z 2 n]
  ring

theorem line_pure_square_all {z : ℝ} (hz : |z|<1) (k : ℝ) :
    HasSum (fun n : ℕ => RadialLine.factor n^2*(k*√(√(1-z^2))*z^n)^2) (k^2) := by
  have hpos : 0<1-z^2 := sub_pos.mpr (square_lt_one hz)
  have hroot : 0<√(1-z^2) := sqrt_pos.mpr hpos
  have hs := (RadialLine.factor_sq_hasSum (z:=(z:ℂ)) (by simpa using hz)).mul_left
    (k^2*√(1-z^2))
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at hs
  have hv : k^2*√(1-z^2)*(√(1-z^2))⁻¹=k^2 := by
    field_simp
  rw [hv] at hs
  refine hs.congr_fun fun n => ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (sqrt_nonneg _),←pow_mul]
  have he : |z|^(2*n)=z^(n*2) := by
    rw [pow_mul,sq_abs,←pow_mul,mul_comm 2 n]
  rw [he]
  ring

theorem factor_zero : RadialLine.factor 0=1 := by
  norm_num [RadialLine.factor]

theorem factor_one_sq : RadialLine.factor 1^2=1/2 := by
  rw [RadialLine.factor_binomial]
  norm_num [div_pow,Real.sq_sqrt]

theorem line_pure_square {z : ℝ} (hz : |z|<1) (k : ℝ) :
    HasSum (fun n : ℕ => RadialLine.factor (n+2)^2*
      (k*√(√(1-z^2))*z^(n+2))^2)
      (k^2*(1-√(1-z^2)*(1+z^2/2))) := by
  rw [hasSum_nat_add_iff (f:=fun n : ℕ => RadialLine.factor n^2*
    (k*√(√(1-z^2))*z^n)^2) 2]
  convert line_pure_square_all hz k using 1
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    factor_zero,one_pow,pow_zero,mul_one,pow_one,factor_one_sq]
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (sqrt_nonneg _)]
  ring

end RadialScalar30
end Strichartz.Free.Stability.SixProbe
