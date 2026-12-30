module

public import Strichartz.GroundTimeIntegrable29
import all Strichartz.GroundTimeIntegrable29
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import all Mathlib.Analysis.Normed.Ring.InfiniteSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact cancellation of the square of a positive-frequency series. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.OscTime

theorem positive_series_measurable {a : ℂ} (ha : 0<a.re)
    (c : ℕ → ℂ) (F : ℝ → ℂ)
    (hF : ∀ t, HasSum (fun n => c n*ρ a t^n) (F t)) :
    AEStronglyMeasurable F volume := by
  apply aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun N : ℕ => (Finset.range N).aestronglyMeasurable_fun_sum
      (fun n _ => ((ρ_cont ha).pow n |>.const_mul (c n)).aestronglyMeasurable))
  exact .of_forall fun t => (hF t).tendsto_sum_nat

theorem positive_series_norm_le {a : ℂ} (ha : 0<a.re)
    (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖)) (F : ℝ → ℂ)
    (hF : ∀ t, HasSum (fun n => c n*ρ a t^n) (F t)) (t : ℝ) :
    ‖F t‖≤∑' n,‖c n‖ := by
  apply (hF t).norm_le_of_bounded hc.hasSum
  intro n
  simp only [norm_mul,Complex.norm_pow,ρ_norm ha,one_pow,mul_one,le_refl]

theorem positive_series_norm_sq_integrable {a : ℂ} (ha : 0<a.re)
    (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖)) (F : ℝ → ℂ)
    (hF : ∀ t, HasSum (fun n => c n*ρ a t^n) (F t)) :
    Integrable (fun t : ℝ => μ a t*‖F t‖^2) := by
  apply ((μ_integrable ha).mul_const ((∑' n,‖c n‖)^2)).mono'
    ((μ_cont ha).aestronglyMeasurable.mul ((positive_series_measurable ha c F hF).norm.pow 2))
  filter_upwards with t
  change ‖μ a t*‖F t‖^2‖≤μ a t*(∑' n,‖c n‖)^2
  rw [Real.norm_of_nonneg (mul_nonneg (μ_pos ha t).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (positive_series_norm_le ha c hc F hF t) 2) (μ_pos ha t).le

set_option maxHeartbeats 1000000 in
theorem positive_series_square_mean_zero {a : ℂ} (ha : 0<a.re)
    (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖)) (h0 : c 0=0)
    (F : ℝ → ℂ) (hF : ∀ t, HasSum (fun n => c n*ρ a t^n) (F t)) :
    (∫ t : ℝ, (μ a t:ℂ)*(F t)^2)=0 := by
  let b : ℕ × ℕ → ℝ := fun n => ‖c n.1‖*‖c n.2‖
  let G : ℕ × ℕ → ℝ → ℂ := fun n t =>
    (c n.1*c n.2)*((μ a t:ℂ)*ρ a t^(n.1+n.2))
  have hb : Summable b := hc.mul_of_nonneg hc (fun n => norm_nonneg _) (fun n => norm_nonneg _)
  have ht (t : ℝ) : HasSum (fun n => G n t) ((μ a t:ℂ)*(F t)^2) := by
    have hc' : Summable (fun n => ‖c n*ρ a t^n‖) := by
      simpa only [norm_mul,Complex.norm_pow,ρ_norm ha,one_pow,mul_one] using hc
    have hp : Summable (fun n : ℕ × ℕ => (c n.1*ρ a t^n.1)*(c n.2*ρ a t^n.2)) :=
      summable_mul_of_summable_norm (f:=fun n : ℕ => c n*ρ a t^n)
        (g:=fun n : ℕ => c n*ρ a t^n) hc' hc'
    have hh := ((hF t).mul (hF t) hp).mul_left (μ a t:ℂ)
    convert hh using 1
    · ext n
      simp only [G,pow_add]
      ring
    · ring
  have hs : HasSum (fun n => ∫ t, G n t) (∫ t, (μ a t:ℂ)*(F t)^2) := by
    refine hasSum_integral_of_dominated_convergence (F:=G) (fun n t => b n*μ a t)
      (fun n => ((power_integrable ha (n.1+n.2)).const_mul _).aestronglyMeasurable)
      ?_ (.of_forall fun t => hb.mul_right (μ a t)) ?_ (.of_forall ht)
    · intro n
      filter_upwards with t
      simp only [G,b,norm_mul,Complex.norm_pow,ρ_norm ha,one_pow,mul_one,
        Complex.norm_real,Real.norm_of_nonneg (μ_pos ha t).le,le_refl]
    · simpa only [tsum_mul_right] using (μ_integrable ha).const_mul (∑' n,b n)
  have he (n : ℕ × ℕ) : (∫ t, G n t)=0 := by
    dsimp only [G]
    erw [MeasureTheory.integral_const_mul,power_mean ha]
    by_cases hn : n.1+n.2=0
    · have h₁ : n.1=0 := by omega
      simp [h₁,h0]
    · simp [zero_pow hn]
  simp_rw [he] at hs
  exact hs.unique hasSum_zero

end Strichartz.Free.Gauss.OscTime
