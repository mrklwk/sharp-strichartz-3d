module

public import Strichartz.GroundMovingLinearTail29
import all Strichartz.GroundMovingLinearTail29
public import Strichartz.GroundMovingLinearMean29
import all Strichartz.GroundMovingLinearMean29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Actual source linear pairing with its Gaussian phase retained. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock

theorem moving_linear_real_integrable {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (η : ℂ) :
    Integrable (fun t : ℝ => OscTime.μ a t*(η*movingLinear ha c d t g).re) := by
  have hi := (moving_linear_integrable ha c d g).const_mul η
  have he : (fun t : ℝ => η*((OscTime.μ a t:ℂ)*movingLinear ha c d t g))=
      (fun t : ℝ => (OscTime.μ a t:ℂ)*(η*movingLinear ha c d t g)) := by
    funext t; ring
  rw [he] at hi
  have hir := hi.re
  change Integrable (fun t : ℝ => ((OscTime.μ a t:ℂ)*(η*movingLinear ha c d t g)).re) at hir
  simpa only [Complex.re_ofReal_mul] using hir

theorem moving_linear_real_mean {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (η : ℂ) :
    (∫ t : ℝ,OscTime.μ a t*(η*movingLinear ha c d t g).re)=
      (η*(angularBasis ha c d).repr g (0,0)).re := by
  have hi := (moving_linear_integrable ha c d g).const_mul η
  have h := Complex.reCLM.integral_comp_comm hi
  change (∫ t : ℝ,(η*((OscTime.μ a t:ℂ)*movingLinear ha c d t g)).re)=
      (∫ t : ℝ,η*((OscTime.μ a t:ℂ)*movingLinear ha c d t g)).re at h
  erw [integral_const_mul,moving_linear_mean] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_left_comm,Complex.re_ofReal_mul]

def sourceLinear (a c : ℂ) (p : LineH) (g : PlaneH) (t : ℝ) : ℝ :=
  (7/3:ℝ)*((5/3:ℂ)*movingForm a c c t (lineSquare p) g).re

theorem source_linear_phase {a : ℂ} (ha : 0<a.re) (c z : ℂ) (p : LineH) (g : PlaneH)
    (hp : p=z • Basis.shifted ha c 0) (t : ℝ) :
    sourceLinear a c p g t=(7/3:ℝ)*(conj (z*z)*movingLinear ha c c t g).re := by
  have he : lineSquare p=(z*z) • shiftedBasis ha c c (0,0) := by
    rw [lineSquare,hp,shiftedBasis,pairBasis_apply,Cube.separatedInput,
      tensor_smul,map_smul]
    rfl
  rw [sourceLinear,he,movingForm,map_smul,inner_smul_left]
  unfold movingLinear movingForm
  congr 2
  ring

theorem source_linear_integrable {a : ℂ} (ha : 0<a.re) (c z : ℂ) (p : LineH) (g : PlaneH)
    (hp : p=z • Basis.shifted ha c 0) :
    Integrable (fun t : ℝ => OscTime.μ a t*sourceLinear a c p g t) := by
  have hi := (moving_linear_real_integrable ha c c g (conj (z*z))).const_mul (7/3:ℝ)
  convert hi using 1
  ext t
  rw [source_linear_phase ha c z p g hp t]
  ring

theorem source_linear_mean_zero {a : ℂ} (ha : 0<a.re) (c z : ℂ) (p : LineH) (g : PlaneH)
    (hp : p=z • Basis.shifted ha c 0)
    (h0 : (angularBasis ha c c).repr g (0,0)=0) :
    (∫ t : ℝ,OscTime.μ a t*sourceLinear a c p g t)=0 := by
  have he : (fun t : ℝ => OscTime.μ a t*sourceLinear a c p g t)=
      (fun t : ℝ => (7/3:ℝ)*(OscTime.μ a t*(conj (z*z)*movingLinear ha c c t g).re)) := by
    funext t
    rw [source_linear_phase ha c z p g hp t]
    ring
  rw [he,integral_const_mul,moving_linear_real_mean,h0,mul_zero,Complex.zero_re,mul_zero]

theorem source_linear_uniform {a : ℂ} (ha : 0<a.re) (c z : ℂ) (p : LineH) (g : PlaneH)
    (hp : p=z • Basis.shifted ha c 0) (hz : ‖z‖=1)
    (h0 : (angularBasis ha c c).repr g (0,0)=0)
    (h1 : (angularBasis ha c c).repr g (1,1)=0) (t : ℝ) :
    |sourceLinear a c p g t|≤(41/100:ℝ)*‖g‖ := by
  rw [source_linear_phase ha c z p g hp t,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7/3)]
  have he : ‖conj (z*z)*movingLinear ha c c t g‖=‖movingLinear ha c c t g‖ := by
    rw [norm_mul,Complex.norm_conj,norm_mul,hz,one_mul,one_mul]
  calc
    _ ≤ (7/3:ℝ)*‖conj (z*z)*movingLinear ha c c t g‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ = (7/3:ℝ)*‖movingLinear ha c c t g‖ := by rw [he]
    _ ≤ _ := moving_linear_uniform ha c c t g h0 h1

end Strichartz.SpectralNextPlaneLimit
