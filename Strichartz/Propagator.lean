module

public import Strichartz.PropagatorKernel
import all Strichartz.PropagatorKernel
public import Strichartz.PropagatorFourier
import all Strichartz.PropagatorFourier
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import all Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Strong convergence of the damped Fourier multipliers
-/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Strichartz.Free

theorem packet_norm_le {b : ℂ} (hb : 0 ≤ b.re) (ξ : R3) : ‖packet b ξ‖ ≤ 1 := by
  rw [packet,Complex.norm_exp,Real.exp_le_one_iff,← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg _)

def symbol (t : ℝ) (n : ℕ) : R3 → ℂ := packet (heatWidth t (eps n))

theorem sym_pos (t : ℝ) (n : ℕ) : 0 < (heatWidth t (eps n)).re := by
  rw [heatWidth_re]
  exact eps_pos n

theorem sym_cont (t : ℝ) (n : ℕ) : Continuous (symbol t n) := by
  unfold symbol packet
  fun_prop

theorem sym_limit (t : ℝ) (ξ : R3) :
    Tendsto (fun n => symbol t n ξ) atTop (𝓝 (phase t ξ)) := by
  have hc : Continuous (fun e => packet (heatWidth t e) ξ) := by
    unfold packet heatWidth
    fun_prop
  have he : packet (heatWidth t 0) ξ = phase t ξ := by
    unfold packet heatWidth phase
    congr 1
    push_cast
    ring
  rw [← he]
  exact (hc.tendsto 0).comp eps_limit

def damp (t : ℝ) (n : ℕ) (g : H) : H :=
  MemLp.toLp (fun ξ => symbol t n ξ * g ξ) (by
    refine (Lp.memLp g).mono ((sym_cont t n).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)) ?_
    filter_upwards with ξ
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (packet_norm_le (sym_pos t n).le ξ))

theorem damp_ae (t : ℝ) (n : ℕ) (g : H) :
    ⇑(damp t n g) =ᵐ[volume] fun ξ => symbol t n ξ * g ξ :=
  MemLp.coeFn_toLp _

theorem damp_tendsto (t : ℝ) (g : H) :
    Tendsto (fun n => damp t n g) atTop (𝓝 (mult t g)) := by
  let F := fun (n : ℕ) (ξ : R3) => ‖(symbol t n ξ - phase t ξ) * g ξ‖^2
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hp : Continuous (fun ξ => symbol t n ξ - phase t ξ) := by
      unfold symbol packet phase
      fun_prop
    have hh : AEStronglyMeasurable (fun ξ : R3 =>
        ‖(symbol t n ξ - phase t ξ) * g ξ‖) volume :=
      (hp.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)).norm
    simpa only [F] using hh.fun_pow 2
  have hb (n : ℕ) : ∀ᵐ ξ ∂volume, ‖F n ξ‖ ≤ 4 * ‖g ξ‖^2 := by
    filter_upwards with ξ
    have h := norm_sub_le (symbol t n ξ) (phase t ξ)
    rw [unit_phase] at h
    have h' : ‖symbol t n ξ‖ ≤ 1 := packet_norm_le (sym_pos t n).le ξ
    dsimp [F]
    rw [abs_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (symbol t n ξ - phase t ξ)])
      (sq_nonneg _)
  have hi := L2.integrable_inner (𝕜 := ℝ) g g
  simp only [real_inner_self_eq_norm_sq] at hi
  have hl (ξ : R3) : Tendsto (fun n => F n ξ) atTop (𝓝 0) := by
    have h := ((((sym_limit t ξ).sub_const (phase t ξ)).mul_const (g ξ)).norm).pow 2
    simpa [F] using h
  have hm := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
    (fun ξ => 4 * ‖g ξ‖^2) hmeas (hi.const_mul 4) hb (Eventually.of_forall hl)
  have he (n : ℕ) : ‖damp t n g - mult t g‖^2 = ∫ ξ, F n ξ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (damp t n g) (mult t g),damp_ae t n g,mult_ae t g] with ξ ha hs ht
    simp only [real_inner_self_eq_norm_sq,ha,Pi.sub_apply,hs,ht,F,sub_mul]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [← he,Real.sqrt_sq (norm_nonneg _),integral_zero,Real.sqrt_zero] using hm.sqrt

/-!
# Explicit oscillatory kernel for the actual free group

The damped operators have absolutely convergent Fourier integrals.
Dominated convergence in the spatial variable gives the desired formula
pointwise for their integral representatives. Strong L² convergence
identifies this limit with the free evolution up to a null set.
-/
theorem smooth_formula (t : ℝ) (n : ℕ) (f : H) (hf : Integrable (⇑f)) :
    ∀ᵐ x ∂volume, fourier.symm (damp t n (fourier f)) x =
      ∫ y, heatKernel t (eps n) (x-y)*f y := by
  have hi : Integrable (fun ξ => symbol t n ξ * fourier f ξ) :=
    (packet_mem (sym_pos t n)).integrable_mul (Lp.memLp (fourier f))
  have he := inverse_fourier_ae _ (damp_ae t n (fourier f)) hi
  filter_upwards [he] with x hx
  exact hx.trans (damped_formula (sym_pos t n) f hf x)

theorem smooth_formula_limit (t : ℝ) (ht : t ≠ 0) (f : H) (hf : Integrable (⇑f)) (x : R3) :
    Tendsto (fun n => ∫ y, heatKernel t (eps n) (x-y)*f y)
      atTop (𝓝 (∫ y, kernel t (x-y)*f y)) := by
  apply tendsto_integral_of_dominated_convergence (fun y => dispersive t * ‖f y‖)
  · intro n
    have hm : Continuous (fun y => heatKernel t (eps n) (x-y)) :=
      (heatKernel_continuous t _).comp (continuous_const.sub continuous_id)
    exact hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  · exact hf.norm.const_mul _
  · intro n
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (heatKernel_le ht (eps_pos n).le _) (norm_nonneg _)
  · filter_upwards with y
    exact (heatKernel_limit ht (x-y)).mul_const (f y)

theorem flow_kernel (t : ℝ) (ht : t ≠ 0) (f : H) (hf : Integrable (⇑f)) :
    ∀ᵐ x ∂volume, flow t f x = ∫ y, kernel t (x-y)*f y := by
  have h : Tendsto (fun n => fourier.symm (damp t n (fourier f))) atTop (𝓝 (flow t f)) :=
    (fourier.symm.continuous.tendsto _).comp (damp_tendsto t (fourier f))
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have he := ae_all_iff.mpr (fun n => smooth_formula t n f hf)
  filter_upwards [hk',he] with x hx he'
  apply tendsto_nhds_unique hx
  exact ((smooth_formula_limit t ht f hf x).comp hk.tendsto_atTop).congr'
    (Eventually.of_forall fun n => (he' (k n)).symm)

end Strichartz.Free
