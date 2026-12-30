module

public import Strichartz.LeaderOrth
import all Strichartz.LeaderOrth

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Center
open Lens

def tilt (v : ℝ → ℂ) (y : ℝ) := (V (v y)-mean v) • v y

theorem tilt_sq (v : ℝ → ℂ) (y : ℝ) :
    ‖tilt v y‖^2 = (V (v y)-mean v)^2*‖v y‖^2 := by
  rw [tilt,Complex.real_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem tilt_mem {v : ℝ → ℂ} (hv : Measurable v)
    (hi : Integrable (fun y => (V (v y)-mean v)^2*‖v y‖^2)) :
    MemLp (tilt v) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr (by simp only [tilt_sq]; exact hi)
  unfold tilt V
  apply Measurable.aestronglyMeasurable
  simp only [Complex.real_smul]
  fun_prop

theorem line_cauchy {v r : ℝ → ℂ} (g : ℂ) (hv : MemLp (tilt v) 2 volume)
    (hr : MemLp r 2 volume) :
    (∫ y, ⟪g * tilt v y,r y⟫_ℝ)^2 ≤ variance v*‖g‖^2*(∫ y, ‖r y‖^2) := by
  have hu : MemLp (fun y => g*tilt v y) 2 volume := hv.const_mul _
  let G := hu.toLp _
  let R := hr.toLp _
  have h : (∫ y, ⟪g * tilt v y,r y⟫_ℝ) = ⟪G,R⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,hr.coeFn_toLp] with y hy he
    exact congrArg₂ (inner ℝ) hy.symm he.symm
  have hg : ‖G‖^2 = variance v*‖g‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,variance,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with y hy
    unfold G
    rw [hy,real_inner_self_eq_norm_sq,norm_mul,mul_pow,tilt_sq,mul_comm]
  have he : ‖R‖^2 = ∫ y, ‖r y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr.coeFn_toLp] with y hy
    unfold R
    rw [hy,real_inner_self_eq_norm_sq]
  rw [h,← hg,← he,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm G R) 2

def deriv (u r : ℂ) := ‖u‖^(4/3:ℝ)*(star u*r).re

theorem deriv_eq (g r : ℂ) (v : ℝ → ℂ) (y : ℝ) :
    deriv (g*v y) r = C*P g^2*(⟪g*tilt v y,r⟫_ℝ + mean v*⟪g*v y,r⟫_ℝ) := by
  erw [deriv,← cpv,tilt,mul_smul_comm,real_inner_smul_left,
    real_inner_eq_re_inner ℂ,RCLike.inner_apply']
  change C*P g^2*V (v y)*(star (g*v y)*r).re =
    C*P g^2*((V (v y)-mean v)*(star (g*v y)*r).re + mean v*(star (g*v y)*r).re)
  ring

theorem mass_eq (g : ℂ) (v : ℝ → ℂ) :
    (∫ y, ‖g*v y‖^(10/3:ℝ)) = C*P g^2*mean v*‖g‖^2 := by
  rw [mean,← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_assoc,cpv]
  calc
    _ = ‖g*v y‖^(4/3:ℝ) * ‖g*v y‖^2 := by
      rw [← Real.rpow_natCast _ 2,← Real.rpow_add_of_nonneg (norm_nonneg _)
        (by norm_num) (by norm_num)]
      norm_num
    _ = _ := by rw [norm_mul,mul_pow]; ring

set_option maxHeartbeats 600000 in
theorem line_bound {v r : ℝ → ℂ} (g : ℂ) (hv : MemLp (tilt v) 2 volume)
    (hr : MemLp r 2 volume)
    (hb : 0 < mean v) (hs : 0 ≤ variance v)
    (hm : (variance v + mean v^2)^2 ≤ mean v * third v)
    (hi : Integrable (fun y => ⟪g*tilt v y,r y⟫_ℝ))
    (hj : Integrable (fun y => ⟪g*v y,r y⟫_ℝ))
    (hz : (∫ y, ⟪g*v y,r y⟫_ℝ) = 0) :
    3*(17/10*(∫ y, ‖g*v y‖^(10/3:ℝ)) + ∫ y, deriv (g*v y) (r y)) ≤
      C * (3397/1000*(4*‖g‖^2*‖g‖^2) + 516/10000*(∫ y, 4*‖g‖^2*‖r y‖^2) +
      7047/10000*third v*(∫ y, ‖r y‖^2) +
      (17/10*b^2*mean v^3*‖g‖^2 - 7047/10000*mean v^3*(∫ y, ‖r y‖^2)) +
      3*(b*mean v)^2*(∫ y, ⟪g*tilt v y,r y⟫_ℝ)) := by
  have hd : (∫ y, deriv (g*v y) (r y)) = C*P g^2*(∫ y, ⟪g*tilt v y,r y⟫_ℝ) := by
    simp only [deriv_eq,integral_const_mul,integral_add hi (hj.const_mul (mean v)),hz,
      mul_zero,add_zero]
  have hc := centered (P_nn g) hb hs hm (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _))
    (line_cauchy g hv hr)
  rw [P_cube] at hc
  rw [mass_eq,hd,integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left hc C_pos.le]

end Strichartz.Free.Center
