module

public import Strichartz.RadialWitnessModes
import all Strichartz.RadialWitnessModes
public import Strichartz.RadialWitnessDisk
import all Strichartz.RadialWitnessDisk

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exact Laplace coefficients of the physical planar radial disk

The calculation is a finite Laguerre dilation followed by the ordinary
change of scale in a half-line integral. -/
noncomputable section
open MeasureTheory Real Set Finset
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss.Spectrum
open Strichartz.Projection.Schur.Planar

theorem exponential_law_integral (f : ℝ → ℝ) :
    (∫ t, f t ∂law) = ∫ t in Ioi (0:ℝ), exp (-t)*f t := by
  rw [law,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with t
  simp [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]

theorem laguerre_integrable (n : ℕ) : Integrable (lag 0 n) law := by
  have hzero (t : ℝ) : lag 0 0 t=1 := by simp [lag,bin]
  simpa only [shape,Nat.cast_zero,pow_zero,one_mul,hzero,mul_one]
    using (moments.orthogonal 0 n 0).1

theorem laguerre_mean (n : ℕ) :
    (∫ t, lag 0 n t ∂law) = if n=0 then 1 else 0 := by
  have hzero (t : ℝ) : lag 0 0 t=1 := by simp [lag,bin]
  have hm : modeSq n 0=1 := by simp [modeSq,shape,Gauss.Spectrum.rise,bin_nat]
  simpa only [shape,Nat.cast_zero,pow_zero,one_mul,hzero,mul_one,hm]
    using (moments.orthogonal 0 n 0).2

theorem scaled_laguerre_mean (n : ℕ) (v : ℝ) :
    (∫ t, lag 0 n (v*t) ∂law) = (1-v)^n := by
  simp_rw [lag_scale]
  rw [integral_finsetSum _ (fun j _ => (laguerre_integrable (n-j)).const_mul _)]
  simp_rw [integral_const_mul,laguerre_mean]
  rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))]
  · simp [scale,bin_nat]
  · intro j hj hjn
    rw [if_neg (show n-j≠0 by have h := mem_range.mp hj; omega),mul_zero]

theorem laguerre_laplace (n : ℕ) {b : ℝ} (hb : 0<b) :
    (∫ t in Ioi (0:ℝ), exp (-(b*t))*lag 0 n t) = b⁻¹*(1-b⁻¹)^n := by
  let f : ℝ → ℝ := fun t => exp (-t)*lag 0 n (b⁻¹*t)
  have he (t : ℝ) : f (b*t) = exp (-(b*t))*lag 0 n t := by
    simp [f,hb.ne']
  rw [← show (fun t : ℝ => f (b*t))=(fun t => exp (-(b*t))*lag 0 n t) from funext he,
    integral_comp_mul_left_Ioi f 0 hb,mul_zero,smul_eq_mul]
  rw [show (∫ t in Ioi (0:ℝ), f t) = ∫ t, lag 0 n (b⁻¹*t) ∂law from
    (exponential_law_integral _).symm,scaled_laguerre_mean]

theorem tilted_laguerre_mean (n : ℕ) {z : ℝ} (hz : z<1) :
    (∫ t, lag 0 n t*exp (-(z/(1-z))*t) ∂law) = (1-z)*z^n := by
  have hd : 0<1-z := by linarith
  rw [exponential_law_integral]
  have he (t : ℝ) : exp (-t)*(lag 0 n t*exp (-(z/(1-z))*t)) =
      exp (-((1-z)⁻¹*t))*lag 0 n t := by
    rw [mul_left_comm,mul_comm (lag 0 n t),← exp_add]
    congr 2
    field_simp
    ring
  simp_rw [he]
  rw [laguerre_laplace n (inv_pos.mpr hd),inv_inv]
  congr 1
  congr 1
  ring

end Strichartz.Free.Stability.SixProbe.RadialWitness
