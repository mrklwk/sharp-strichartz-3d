module

public import Strichartz.SmoothPlaneCut
import all Strichartz.SmoothPlaneCut

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Stability of the Gaussian regularizer at near-unit outputs

Each cutoff has a squared displacement bounded by its loss of squared norm.
The two losses telescope across the Fourier isometry. This controls moving
inputs, for which pointwise convergence of the regularizers alone would
not suffice.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Strichartz.Free.Smooth
open DimFlow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem norm_sq_integral (f : Input E) : ‖f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem cut_deficit (n : ℕ) (f : Input E) :
    ‖f - cut E n f‖^2 ≤ ‖f‖^2 - ‖cut E n f‖^2 := by
  have hi (u : Input E) : Integrable (fun x => ‖u x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  rw [le_sub_iff_add_le,norm_sq_integral,norm_sq_integral,norm_sq_integral,
    ← integral_add (hi _) (hi _)]
  refine integral_mono_ae ((hi _).add (hi _)) (hi _) ?_
  filter_upwards [Lp.coeFn_sub f (cut E n f),cut_ae n f] with x he hc
  simp only [he,Pi.sub_apply,hc,← one_sub_mul,norm_mul,mul_pow,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← add_mul]
  apply mul_le_of_le_one_left (sq_nonneg _)
  nlinarith [mask_pos n x,mask_le n x]

theorem approx_deficit (n : ℕ) (f : Input E) :
    ‖f - approx E n f‖^2 ≤ 2 * (‖f‖^2 - ‖approx E n f‖^2) := by
  let U := DimFlow.fourier E
  have h₁ := cut_deficit n f
  have h₂ : ‖cut E n f - approx E n f‖^2 ≤ ‖cut E n f‖^2 - ‖approx E n f‖^2 := by
    have he : U (approx E n f) = cut E n (U (cut E n f)) := U.apply_symm_apply _
    rw [← U.norm_map (_ - _),← U.norm_map (cut E n f),← U.norm_map (approx E n f),
      map_sub,he]
    exact cut_deficit n _
  have ht := norm_sub_le_norm_sub_add_norm_sub f (cut E n f) (approx E n f)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  linarith only [sq_nonneg (‖f - cut E n f‖ - ‖cut E n f - approx E n f‖),h₁,h₂]

theorem approx_close {f : ℕ → Input E} (hf : ∀ n, ‖f n‖ = 1)
    (ht : Tendsto (fun n => ‖approx E n (f n)‖) atTop (𝓝 1)) :
    Tendsto (fun n => ‖f n - approx E n (f n)‖) atTop (𝓝 0) := by
  have he : Tendsto (fun n => 2 * (1 - ‖approx E n (f n)‖^2)) atTop (𝓝 0) := by
    simpa only [one_pow,sub_self,mul_zero] using
      (((ht.pow 2).const_sub (1:ℝ)).const_mul (2:ℝ))
  have hs : Tendsto (fun n => ‖f n - approx E n (f n)‖^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => sq_nonneg _) (fun n => ?_)
    simpa only [hf n,one_pow] using approx_deficit n (f n)
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

end Strichartz.Free.Smooth
