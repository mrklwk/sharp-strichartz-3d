module

public import Strichartz.GroundParseval29
import all Strichartz.GroundParseval29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Moment cancellation passes through bounded physical L2 approximants.
This avoids requiring an absolutely convergent series for the limit. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Strichartz.Free.Gauss.OscTime

theorem power_cancellation_of_bounded_limit {a : ℂ} (ha : 0<a.re)
    (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (M : ℝ) (k : ℕ)
    (hF : ∀ n,AEStronglyMeasurable (F n) volume)
    (hb : ∀ n,∀ᵐ t ∂volume,‖F n t‖≤M)
    (hlim : ∀ᵐ t ∂volume,Tendsto (fun n => F n t) atTop (𝓝 (G t)))
    (hz : ∀ n,(∫ t : ℝ,(μ a t:ℂ)*(F n t)^k)=0) :
    (∫ t : ℝ,(μ a t:ℂ)*(G t)^k)=0 := by
  have hi : Tendsto (fun n => ∫ t : ℝ,(μ a t:ℂ)*(F n t)^k)
      atTop (𝓝 (∫ t : ℝ,(μ a t:ℂ)*(G t)^k)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => μ a t*M^k)
    · intro n
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (μ_cont ha).aestronglyMeasurable).mul ((hF n).pow k)
    · exact (μ_integrable ha).mul_const _
    · intro n
      filter_upwards [hb n] with t ht
      change ‖(μ a t:ℂ)*(F n t)^k‖≤μ a t*M^k
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (μ_pos ha t).le,Complex.norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht k) (μ_pos ha t).le
    · filter_upwards [hlim] with t ht
      exact (ht.pow k).const_mul (μ a t:ℂ)
  simp only [hz] at hi
  exact tendsto_nhds_unique hi tendsto_const_nhds

end Strichartz.Free.Gauss.OscTime
