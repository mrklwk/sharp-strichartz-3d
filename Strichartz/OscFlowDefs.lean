module

public import Strichartz.BasisShift
import all Strichartz.BasisShift
public import Strichartz.FactorFlowSlices
import all Strichartz.FactorFlowSlices

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The moving center and inverse spatial scale for a line Gaussian. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis

def denom (a : ℂ) (t : ℝ) : ℂ := 1 + 2 * Complex.I * ↑t * a

def center (a c : ℂ) (t : ℝ) : ℝ :=
  scale a * (c.re/a.re * (1-2*t*a.im) + 2*t*c.im)

def nu (a : ℂ) (t : ℝ) : ℝ := √a.re / ‖denom a t‖

theorem denom_re (a : ℂ) (t : ℝ) : (denom a t).re = 1 - 2*t*a.im := by
  simp [denom,Complex.mul_re,Complex.mul_im]
  ring

theorem denom_im (a : ℂ) (t : ℝ) : (denom a t).im = 2*t*a.re := by
  simp [denom,Complex.mul_re,Complex.mul_im]

variable {a : ℂ} (ha : 0 < a.re)
include ha

theorem denom_ne (t : ℝ) : denom a t ≠ 0 := by
  intro h
  have hr := denom_re a t
  have hi := denom_im a t
  rw [h,Complex.zero_re] at hr
  rw [h,Complex.zero_im] at hi
  have ht := (mul_eq_zero.mp hi.symm).resolve_right ha.ne'
  rw [ht,zero_mul,sub_zero] at hr
  exact zero_ne_one hr

theorem nu_pos (t : ℝ) : 0 < nu a t :=
  div_pos (Real.sqrt_pos.mpr ha) (norm_pos_iff.mpr (denom_ne ha t))

theorem nu_sq (t : ℝ) : nu a t ^ 2 = a.re / Complex.normSq (denom a t) := by
  rw [nu,div_pow,sq_sqrt ha.le,Complex.normSq_eq_norm_sq]

theorem width_re (t : ℝ) : (a / denom a t).re = nu a t ^ 2 := by
  rw [Complex.div_re,denom_re,denom_im,nu_sq ha,← add_div]
  congr 1
  ring

theorem width_pos (t : ℝ) : 0 < (a / denom a t).re := by
  rw [width_re ha]
  exact sq_pos_of_pos (nu_pos ha t)

theorem linear_re (c : ℂ) (t : ℝ) :
    (c * (↑(scale a):ℂ) / denom a t).re = nu a t ^ 2 * center a c t := by
  rw [Complex.div_re,denom_re,denom_im,nu_sq ha,← add_div,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,center]
  have hn := Complex.normSq_pos.mpr (denom_ne ha t)
  field_simp
  ring

theorem center_eq (c : ℂ) (t : ℝ) :
    (↑(scale a):ℂ) * ↑(center a c t) =
      (c + conj c)*denom a t - 4 * Complex.I * t * ↑a.re * c := by
  have hs : (↑(scale a):ℂ)^2 = 2 * ↑a.re := by exact_mod_cast scale_sq ha
  rw [center,Complex.ofReal_mul,← mul_assoc,← sq,hs]
  have hn : (↑a.re:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  push_cast
  field_simp
  apply Complex.ext <;> simp [denom,Complex.mul_re,Complex.mul_im] <;> ring

end Strichartz.Free.Gauss.Line.Fock.Basis
