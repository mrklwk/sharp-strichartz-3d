module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all Mathlib.MeasureTheory.Integral.DominatedConvergence

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A varying majorant for real-valued integrals -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Strichartz.Free.Gauss
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem variable_bound {F B : ℕ → X → ℝ} {f b : X → ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hf : Integrable f μ)
    (hB : ∀ n, Integrable (B n) μ) (hb : Integrable b μ)
    (hu : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ B n x) (hv : ∀ᵐ x ∂μ, ‖f x‖ ≤ b x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hs : ∀ᵐ x ∂μ, Tendsto (fun n => B n x) atTop (𝓝 (b x)))
    (hI : Tendsto (fun n => ∫ x, B n x ∂μ) atTop (𝓝 (∫ x, b x ∂μ))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let D (n : ℕ) (x : X) := min (b x) (B n x - ‖F n x - f x‖)
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖D n x‖ ≤ b x := by
    filter_upwards [hu n,hv] with x hx hy
    have hp := (norm_nonneg _).trans hy
    have hq := (norm_sub_le (F n x) (f x)).trans (add_le_add hx hy)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_min (by linarith only [hp]) (by linarith only [hq]),min_le_left _ _⟩
  have hD (n : ℕ) : Integrable (D n) μ :=
    hb.mono' (hb.1.aemeasurable.min ((hB n).1.sub (((hF n).1.sub hf.1).norm)).aemeasurable).aestronglyMeasurable (hbound n)
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => D n x) atTop (𝓝 (b x)) := by
    filter_upwards [ht,hs] with x hx hy
    simpa only [sub_self,norm_zero,sub_zero,min_self] using
      (tendsto_const_nhds (x := b x)).min (hy.sub (hx.sub_const (f x)).norm)
  have hlim := tendsto_integral_of_dominated_convergence _ (fun n => (hD n).1) hb hbound hl
  have hz := hI.sub hlim
  rw [sub_self] at hz
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => norm_nonneg _) ?_
  intro n
  change ‖(∫ x, F n x ∂μ) - ∫ x, f x ∂μ‖ ≤ (∫ x, B n x ∂μ) - ∫ x, D n x ∂μ
  rw [← integral_sub (hF n) hf,← integral_sub (hB n) (hD n)]
  refine norm_integral_le_of_norm_le ((hB n).sub (hD n)) (.of_forall fun x => ?_)
  exact le_sub_comm.mpr (min_le_right _ _)

end Strichartz.Free.Gauss

