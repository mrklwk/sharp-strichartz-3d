module

public import Strichartz.SixWeight
import all Strichartz.SixWeight
public import Strichartz.SixSublevel
import all Strichartz.SixSublevel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Restrict the total invariants to a measurable set with bounded
energy. This controls every relative moment needed below. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.Six
open ProductL2

theorem Pack.cut_form (p : Pack) {x : p.more.Space} (hx : x ∈ hull p.slots)
    (c : Phase) {S : Set Phase} (hs : MeasurableSet S) :
    ∃ f : Plane₂ × Phase → ℂ, Measurable f ∧ ∀ᵐ z ∂p.more.μ, p.cut x c S z = f (p.info z) := by
  obtain ⟨g,hg,he⟩ := p.slot_form hx
  let M := fun z : Plane₂ × Phase => momentum z.1 + z.2
  have hm : Measurable M := (continuous_momentum.measurable.comp measurable_fst).add measurable_snd
  refine ⟨fun z => (M ⁻¹' S).indicator (fun u => conj (g u) * gaussianChar c (M u)) z,
    ((Complex.continuous_conj.measurable.comp hg).mul
      ((continuous_gaussianChar c).measurable.comp hm)).indicator (hs.preimage hm),?_⟩
  filter_upwards [he] with z hz
  unfold Pack.cut Pack.weight
  simp only [indicator,mem_preimage,hz]
  rfl

theorem Pack.swap_weight (p : Pack) (x : p.more.more.Space) (c : Phase) (a b : ℕ) :
    (fun z => power a b z.2.1 * p.more.weight x c z) =ᵐ[p.more.more.μ]
      fun z => ⟪x z,p.exchange (tensor (mon c a b) (p.more.pure (probe c))) z⟫_ℂ := by
  filter_upwards [p.exchanged_ae c a b] with z h
  rw [h,Pack.weight,power,RCLike.inner_apply']
  ring

theorem Pack.swap_weight_integrable (p : Pack) (x : p.more.more.Space) (c : Phase)
    (a b : ℕ) : Integrable (fun z => power a b z.2.1 * p.more.weight x c z) p.more.more.μ :=
  (L2.integrable_inner (𝕜 := ℂ) x _).congr (p.swap_weight x c a b).symm

variable (n a b : ℕ) (x : (stack n).more.more.Space) (c : Phase)
    {S : Set Phase} (hs : MeasurableSet S) {R : ℝ} (hr : ∀ M ∈ S, energy M ≤ R)

include hs hr

theorem split_cut (j : ℕ) :
    Integrable (fun z => (↑‖(splitSlot n z.2).2.1‖:ℂ)^j * (stack n).more.cut x c S z)
      (stack n).more.more.μ := by
  obtain ⟨C,hc,h⟩ := split_bounded n R
  refine (stack n).more.bounded_weight x c hs
    ((((split_preserving n).measurable.comp measurable_snd).snd.fst.norm.complex_ofReal).pow_const j)
    (pow_nonneg hc j) ?_
  intro z hz
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) (h z.2 ?_) j
  have ht := hr _ hz
  change energy (momentum z.1 + (stack n).more.moment z.2) ≤ R at ht
  rw [energy_add] at ht
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans ht

theorem poly_cut :
    Integrable (fun z => slotPoly (n+2) a b ((stack n).more.moment z.2) *
      (stack n).more.cut x c S z) (stack n).more.more.μ := by
  obtain ⟨C,hc,h⟩ := slot_bounded n a b R
  refine (stack n).more.bounded_weight x c hs
    ((slot_measurable _ _ _).comp ((stack n).more.measurable.comp measurable_snd)) hc ?_
  intro z hz
  apply h z.2
  have ht := hr _ hz
  change energy (momentum z.1 + (stack n).more.moment z.2) ≤ R at ht
  rw [energy_add] at ht
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans ht

end Strichartz.Free.Stability.Six
