module

public import Strichartz.SixConditional
import all Strichartz.SixConditional
public import Strichartz.SixLead
import all Strichartz.SixLead

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exhaust the invariant variables without assuming a uniform bound
on the coefficients of the lower-degree terms. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology ComplexConjugate
namespace Strichartz.Free.Stability.Six
open ProductL2

def size (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → Phase → ℂ) (M : Phase) :=
  |energy M| + ∑ i ∈ s, ‖f i M‖

theorem size_measurable {s : Finset (ℕ × ℕ)} {f : ℕ × ℕ → Phase → ℂ}
    (hf : ∀ i ∈ s, Measurable (f i)) : Measurable (size s f) :=
  (show Continuous (fun M => |energy M|) by unfold energy; fun_prop).measurable.add
    (Finset.measurable_fun_sum _ (fun i hi => (hf i hi).norm))

theorem size_energy (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → Phase → ℂ) (M : Phase) :
    energy M ≤ size s f M :=
  (le_abs_self _).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

theorem size_bound {s : Finset (ℕ × ℕ)} (f : ℕ × ℕ → Phase → ℂ) (M : Phase)
    {i : ℕ × ℕ} (hi : i ∈ s) : ‖f i M‖ ≤ size s f M :=
  (Finset.single_le_sum (f := fun j => ‖f j M‖) (fun _ _ => norm_nonneg _) hi).trans
    (le_add_of_nonneg_left (abs_nonneg _))

theorem Pack.cut_limit (p : Pack) (x : p.more.Space) (c : Phase) {L : Phase → ℝ}
    (hL : Measurable L) (A : Plane₂ × p.α → ℂ) {w : p.more.Space}
    (h : (fun z => A z * p.weight x c z) =ᵐ[p.more.μ] fun z => ⟪x z,w z⟫_ℂ) :
    Tendsto (fun N : ℕ => ∫ z, A z * p.cut x c {M | L M ≤ N} z ∂p.more.μ)
      atTop (𝓝 ⟪x,w⟫_ℂ) := by
  let S := fun N : ℕ => {z | L (p.more.moment z) ≤ N}
  have hm (N) : MeasurableSet (S N) := measurableSet_le (hL.comp p.more.measurable) measurable_const
  have hs : Monotone S := by
    intro i j hij z hz
    exact le_trans (show L (p.more.moment z) ≤ (i:ℝ) from hz) (show (i:ℝ) ≤ j by exact_mod_cast hij)
  have hu : ⋃ i, S i = univ := by
    ext z
    simp only [S,mem_iUnion,mem_setOf_eq,mem_univ,iff_true]
    exact exists_nat_ge _
  have ht := tendsto_setIntegral_of_monotone hm hs
    (show IntegrableOn (fun z => A z * p.weight x c z) (⋃ i, S i) p.more.μ from
      ((L2.integrable_inner (𝕜 := ℂ) x w).congr h.symm).integrableOn)
  rw [hu,setIntegral_univ,integral_congr_ae h] at ht
  rw [L2.inner_def]
  refine ht.congr' (.of_forall fun N => ?_)
  rw [← integral_indicator (hm N)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : L (p.more.moment z) ≤ N <;> simp [S,Pack.cut,hz]

end Strichartz.Free.Stability.Six
