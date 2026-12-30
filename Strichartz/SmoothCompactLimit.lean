module

public import Strichartz.SmoothPlaneCut
import all Strichartz.SmoothPlaneCut

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Strong convergence of the two Gaussian cutoffs -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Strichartz.Free.Smooth

variable {E : Type} [NormedAddCommGroup E]

theorem mask_tendsto (x : E) : Tendsto (fun n => mask n x) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => -‖x‖^2 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  simpa only [mask,Real.exp_zero] using ht.rexp

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem cut_tendsto (f : DimFlow.Input E) :
    Tendsto (fun n => cut E n f) atTop (𝓝 f) := by
  let F := fun (n : ℕ) (x : E) => (mask n x - 1)^2 * ‖f x‖^2
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    apply Measurable.aestronglyMeasurable
    have h := (Lp.stronglyMeasurable f).measurable
    unfold F mask
    fun_prop
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
  have hb (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ ‖f x‖^2 := by
    filter_upwards with x
    unfold F
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [mask_le n x,mask_pos n x])
  have hl (x : E) : Tendsto (fun n => F n x) atTop (𝓝 0) := by
    simpa [F] using (((mask_tendsto x).sub_const 1).pow 2).mul_const (‖f x‖^2)
  have ht := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
    _ hm hi hb (.of_forall hl)
  have he (n : ℕ) : ‖cut E n f - f‖^2 = ∫ x, F n x := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (cut E n f) f,cut_ae n f] with x hx hx'
    rw [real_inner_self_eq_norm_sq,hx,Pi.sub_apply,hx',← sub_one_mul,
      norm_mul,mul_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [← he,Real.sqrt_sq (norm_nonneg _),integral_zero,Real.sqrt_zero] using ht.sqrt

theorem approx_tendsto (f : DimFlow.Input E) :
    Tendsto (fun n => approx E n f) atTop (𝓝 f) := by
  let U := DimFlow.fourier E
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (cut_tendsto f)).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (cut_tendsto (U f)))
  rw [add_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) ?_
  intro n
  change ‖U.symm (cut E n (U (cut E n f))) - f‖ ≤
    ‖cut E n f - f‖ + ‖cut E n (U f) - U f‖
  rw [← U.norm_map (U.symm _ - f),map_sub,U.apply_symm_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cut E n (U f)) _).trans (add_le_add_left ?_ _)
  rw [← map_sub,← map_sub]
  exact (cut_le n _).trans_eq (U.norm_map _)

end Strichartz.Free.Smooth
