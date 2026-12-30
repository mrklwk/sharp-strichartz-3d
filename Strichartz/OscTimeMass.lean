module

public import Strichartz.FreeMass
import all Strichartz.FreeMass

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Normalization of the complex Gaussian time phase. The measure μ(t) dt
is the pullback of a probability Cauchy law by a real affine map. -/
noncomputable section
open MeasureTheory Real Filter
open scoped ComplexConjugate Topology
namespace Strichartz.Free.Gauss.OscTime

def d (a : ℂ) (t : ℝ) := 1 + 2 * Complex.I * (t:ℂ) * a
def ρ (a : ℂ) (t : ℝ) := conj (d a t) / d a t
def μ (a : ℂ) (t : ℝ) := 2*a.re/(π*‖d a t‖^2)

theorem d_re (a : ℂ) (t : ℝ) : (d a t).re = 1 - 2*t*a.im := by
  simp [d,Complex.mul_re,Complex.mul_im]
  ring

theorem d_im (a : ℂ) (t : ℝ) : (d a t).im = 2*t*a.re := by
  simp [d,Complex.mul_re,Complex.mul_im]

theorem d_sq (a : ℂ) (t : ℝ) : ‖d a t‖^2 = 1 - 4*a.im*t + 4*‖a‖^2*t^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,d_re,d_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem d_cont (a : ℂ) : Continuous (d a) := by unfold d; fun_prop

variable {a : ℂ} (ha : 0 < a.re)
include ha

theorem a_ne : a ≠ 0 := by
  intro h
  simp [h] at ha

theorem d_ne (t : ℝ) : d a t ≠ 0 := by
  intro h
  have hs := d_im a t
  rw [h,Complex.zero_im] at hs
  have ht : t = 0 := by simpa [ha.ne'] using hs.symm
  simp [d,ht] at h

theorem μ_pos (t : ℝ) : 0 < μ a t := by
  have ht := norm_pos_iff.mpr (d_ne ha t)
  unfold μ
  positivity

theorem μ_cont : Continuous (μ a) := by
  have hn : Continuous (fun _ : ℝ => 2*a.re) := continuous_const
  have hd : Continuous (fun t : ℝ => π*‖d a t‖^2) :=
    continuous_const.mul ((d_cont a).norm.pow 2)
  exact hn.div hd (fun t =>
    show π*‖d a t‖^2 ≠ 0 from
      mul_ne_zero pi_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (d_ne ha t))))

theorem ρ_cont : Continuous (ρ a) :=
  (d_cont a).star.div (d_cont a) (d_ne ha)

theorem ρ_norm (t : ℝ) : ‖ρ a t‖ = 1 := by
  rw [ρ,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr (d_ne ha t))]

theorem μ_affine (t : ℝ) :
    μ a t = ((2*‖a‖^2/a.re)/π) * (1 + ((2*‖a‖^2/a.re)*t + -(a.im/a.re))^2)⁻¹ := by
  have hn := norm_pos_iff.mpr (a_ne ha)
  have ht := norm_pos_iff.mpr (d_ne ha t)
  unfold μ
  field_simp
  rw [d_sq,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem μ_mass : (∫ t, μ a t) = 1 := by
  have hn := norm_pos_iff.mpr (a_ne ha)
  have hr : 0 < 2*‖a‖^2/a.re := by positivity
  simp_rw [μ_affine ha]
  rw [integral_const_mul,Lens.rescale_time (fun x : ℝ => (1+x^2)⁻¹) hr,
    integral_univ_inv_one_add_sq]
  field_simp

theorem μ_integrable : Integrable (μ a) :=
  Integrable.of_integral_ne_zero ((μ_mass ha).trans_ne one_ne_zero)

end Strichartz.Free.Gauss.OscTime
