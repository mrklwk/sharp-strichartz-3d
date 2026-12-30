module

public import Strichartz.Packet
import all Strichartz.Packet
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all Mathlib.MeasureTheory.Integral.DominatedConvergence

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Passing quadratic exponential variations under the integral -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Gauss

variable {T : R3 → ℂ} {g : H} {r : ℝ}

def Envelope (g : H) (T : R3 → ℂ) (r : ℝ) : Prop :=
  MemLp (fun x => g x * (↑(Real.exp (r*‖T x‖)) : ℂ)) 2 volume

theorem Envelope.dom (he : Envelope g T r) (u : H) :
    Integrable (fun x => ‖u x‖ * ‖g x‖ * Real.exp (r*‖T x‖)) := by
  have ht := (Lp.memLp u).norm.integrable_mul (MemLp.norm he)
  simpa only [Pi.mul_def,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_assoc] using ht

theorem variation_limit {Z : Type} [NormedRing Z] [NormedAlgebra ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {a : R3 → Z} (ha : Measurable a) {W : ℝ → ℂ → Z} {w : ℂ → Z}
    (hT : Measurable T) (hW : ∀ t, Measurable (W t))
    {C : ℝ} (hc : 0 < r) (hb : ∀ t : ℝ, |t| ≤ r/4 → ∀ z, ‖W t z‖ ≤ C*Real.exp (r*‖z‖))
    (hd : Integrable (fun x => ‖a x‖*Real.exp (r*‖T x‖)))
    (hl : ∀ z, Tendsto (fun t => W t z) (𝓝[≠] (0:ℝ)) (𝓝 (w z))) :
    Tendsto (fun t => ∫ x, a x * W t (T x)) (𝓝[≠] (0:ℝ)) (𝓝 (∫ x, a x * w (T x))) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun t => (ha.mul ((hW t).comp hT)).aestronglyMeasurable)
    ?_ (hd.const_mul C) (.of_forall fun x => (hl (T x)).const_mul (a x))
  have hn : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), |t| ≤ r/4 := by
    exact (continuous_abs.tendsto (0:ℝ)).eventually (ge_mem_nhds (by rw [abs_zero]; positivity))
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with t ht
  refine .of_forall fun x => ?_
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hb t ht _) (norm_nonneg _)).trans_eq
    (mul_left_comm _ _ _))

end Strichartz.Free.Gauss
