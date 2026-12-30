module

public import Strichartz.FreeGaussian
import all Strichartz.FreeGaussian
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import all Mathlib.Analysis.SpecialFunctions.Pow.Continuity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Boundary values of the dispersive kernel
The bound for nonzero time applies uniformly to the damped kernels.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Strichartz.Free

def heatWidth (t e : ℝ) : ℂ := (e:ℂ) + ↑(4*π^2*t:ℝ)*Complex.I
def heatKernel (t e : ℝ) (x : R3) : ℂ :=
  let b := heatWidth t e
  amplitude b * Complex.exp (-(π:ℂ)^2 * (↑‖x‖ : ℂ)^2 / b)
def kernel (t : ℝ) := heatKernel t 0
def dispersive (t : ℝ) := (π / |4*π^2*t|) ^ (3/2:ℝ)
def eps (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
theorem eps_limit : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
theorem heatWidth_re (t e : ℝ) : (heatWidth t e).re = e := by simp [heatWidth,pow_two]
theorem heatWidth_im (t e : ℝ) : (heatWidth t e).im = 4*π^2*t := by simp [heatWidth,pow_two]

theorem heatWidth_ne {t : ℝ} (ht : t ≠ 0) (e : ℝ) : heatWidth t e ≠ 0 := by
  have h : 4*π^2*t ≠ 0 := mul_ne_zero (by positivity) ht
  intro he
  apply h
  rw [← heatWidth_im t e,he,Complex.zero_im]

theorem heatKernel_continuous (t e : ℝ) : Continuous (heatKernel t e) := by
  unfold heatKernel
  simp only [div_eq_mul_inv]
  fun_prop

theorem kernel_continuous (t : ℝ) : Continuous (kernel t) := heatKernel_continuous t 0

theorem heatKernel_le {t e : ℝ} (ht : t ≠ 0) (he : 0 ≤ e) (x : R3) :
    ‖heatKernel t e x‖ ≤ dispersive t := by
  have h : 0 < |4*π^2*t| := abs_pos.mpr (mul_ne_zero (by positivity) ht)
  have hb : |4*π^2*t| ≤ ‖heatWidth t e‖ := by
    rw [← heatWidth_im t e]
    exact Complex.abs_im_le_norm _
  have hr : (-(π:ℂ)^2 * (↑‖x‖ : ℂ)^2 / heatWidth t e).re ≤ 0 := by
    rw [Complex.div_re,heatWidth_re]
    simp only [pow_two,Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,neg_zero,zero_div]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)) he)
      (Complex.normSq_nonneg _)
  unfold heatKernel amplitude dispersive
  rw [norm_mul,Complex.norm_exp,Complex.norm_cpow_real,norm_div,Complex.norm_real,
    Real.norm_of_nonneg pi_pos.le]
  exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hr)).trans
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left pi_pos.le h hb) (by norm_num))

theorem kernel_bound (t : ℝ) (ht : t ≠ 0) : ∃ C : ℝ, ∀ x, ‖kernel t x‖ ≤ C :=
  ⟨dispersive t,heatKernel_le ht le_rfl⟩

theorem heatKernel_limit {t : ℝ} (ht : t ≠ 0) (x : R3) :
    Tendsto (fun n => heatKernel t (eps n) x) atTop (𝓝 (kernel t x)) := by
  have hw : Continuous (heatWidth t) := by unfold heatWidth; fun_prop
  have hr : 0 ≤ ((π:ℂ) / heatWidth t 0).re := by
    simp [Complex.div_re,heatWidth_re]
  have hv (c : ℂ) : ContinuousAt (fun e => c / heatWidth t e) 0 := by
    exact (continuousAt_const (y := c)).div (hw.continuousAt (x := 0)) (heatWidth_ne ht 0)
  have hc : ContinuousAt (fun e => amplitude (heatWidth t e)) 0 :=
    (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hr)
      (show 0 < (↑(3/2:ℝ) : ℂ).re by rw [Complex.ofReal_re]; norm_num)).comp
      (f := fun e => (π:ℂ) / heatWidth t e) (hv π)
  have h : ContinuousAt (fun e => heatKernel t e x) 0 :=
    hc.mul (hv (-(π:ℂ)^2 * (↑‖x‖ : ℂ)^2)).cexp
  exact h.tendsto.comp eps_limit

end Strichartz.Free
