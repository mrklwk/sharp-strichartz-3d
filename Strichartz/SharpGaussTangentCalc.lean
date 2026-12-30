module

public import Strichartz.SharpGaussTangentDeriv
import all Strichartz.SharpGaussTangentDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import all Mathlib.Analysis.InnerProductSpace.Calculus

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Stationarity of a normalized overlap under complex perturbations -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss

private theorem along {F : ℂ → ℂ} {A : ℂ} (df : HasDerivAt F A 0) (w : ℂ) :
    HasDerivAt (fun z : ℂ => F (z*w)) (A*w) (↑(0:ℝ) : ℂ) := by
  have d : HasDerivAt F A ((0:ℂ)*w) := by simpa using df
  simpa only [Function.comp_def,one_mul,Complex.ofReal_zero] using
    d.comp 0 ((hasDerivAt_id' (0:ℂ)).mul_const w)

theorem normalized_stationary {F G : ℂ → ℂ} {A B : ℂ}
    (df : HasDerivAt F A 0) (dg : HasDerivAt G B 0) (hg : G 0 = 1)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), ‖F z‖^2 ≤ ‖F 0‖^2 * (G ↑(2*z.re)).re) :
    A = F 0 * ↑B.re := by
  by_cases hz : F 0 = 0
  · have hzero : F =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [h] with z he
      rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))
    rw [hz,zero_mul]
    exact df.unique ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq hzero)
  have deriv (w : ℂ) :
      2 * ((A * conj (F 0)) * w).re = ‖F 0‖^2 * (B.re * (2*w.re)) := by
    let fn := fun t : ℝ => ‖F (↑t*w)‖^2 - ‖F 0‖^2 * (G (↑t*↑(2*w.re))).re
    have hm : IsLocalMax fn 0 := by
      have ht : Tendsto (fun t : ℝ => (t:ℂ)*w) (𝓝 0) (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto 0).mul_const w
      filter_upwards [ht.eventually h] with t hh
      unfold fn
      simp only [Complex.ofReal_zero,zero_mul,hg,Complex.one_re,mul_one,sub_self]
      apply sub_nonpos.mpr
      have he : (↑(2*((t:ℂ)*w).re) : ℂ) = ↑t * ↑(2*w.re) := by
        rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        push_cast
        ring
      rw [he] at hh
      exact hh
    have hdf := (along df w).comp_ofReal.norm_sq
    have hdg := (along dg ↑(2*w.re)).real_of_complex
    have hd := hm.hasDerivAt_eq_zero (hdf.sub (hdg.const_mul (‖F 0‖^2)))
    rw [sub_eq_zero,Complex.inner,Complex.ofReal_zero,zero_mul,mul_right_comm A w,
      Complex.mul_re B,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hd
    exact hd
  have hr : (A * conj (F 0)).re = ‖F 0‖^2 * B.re := by
    have ht := deriv 1
    rw [mul_one,Complex.one_re] at ht
    linarith only [ht]
  have hi : (A * conj (F 0)).im = 0 := by
    have ht := deriv Complex.I
    rw [Complex.mul_I_re,Complex.I_re,mul_zero,mul_zero,mul_zero] at ht
    linarith only [ht]
  apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hz)
  change A * conj (F 0) = F 0 * ↑B.re * conj (F 0)
  rw [mul_right_comm (F 0),Complex.mul_conj']
  apply Complex.ext <;> simp [hr,hi,← Complex.ofReal_pow]

end Strichartz.Free.Gauss
