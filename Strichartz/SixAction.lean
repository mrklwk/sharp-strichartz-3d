module

public import Strichartz.SixCutLimit
import all Strichartz.SixCutLimit
public import Strichartz.SixLabels
import all Strichartz.SixLabels

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The conditional moment has the claimed triangular action against
every vector in the slot subspace, including both orders of a and b.
The auxiliary truncations disappear by monotone exhaustion of sets. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Stability.Six
open ProductL2

theorem Pack.first_cut (p : Pack) (x : p.more.Space) (c : Phase) (a b : ℕ)
    {S : Set Phase} (hs : MeasurableSet S) :
    Integrable (fun z => power a b z.1 * p.cut x c S z) p.more.μ := by
  refine ((p.weight_power_integrable x c a b).indicator (hs.preimage p.more.measurable)).congr ?_
  exact .of_forall fun z => by
    by_cases hz : p.more.moment z ∈ S <;> simp [Pack.cut,hz]

theorem slot_action (n : ℕ) : SlotAction n := by
  intro a b c x hx hlow
  obtain ⟨s,f,hf,he⟩ := slot_lead (n+2) a b (by omega)
  have hm := size_measurable (s := s) (f := f) (fun i hi => (hf i hi).2)
  let p := stack n
  let l := (↑(slotEntry (n+2) (a+b) (min a b)):ℂ)
  have ht := p.more.cut_limit x c hm (fun z => power a b z.2.1) (p.swap_weight x c a b)
  have hu := p.more.cut_limit x c hm (fun z => power a b z.1) (p.more.power_weight x c a b)
  apply tendsto_nhds_unique ht
  refine (hu.const_mul l).congr' ?_
  filter_upwards with N
  let S := {M | size s f M ≤ (N:ℝ)}
  have hs : MeasurableSet S := measurableSet_le hm measurable_const
  have hr : ∀ M ∈ S, energy M ≤ (N:ℝ) := fun M hM => (size_energy s f M).trans hM
  let w := p.more.cut x c S
  let L := fun z : p.more.more.α => power a b z.1 * w z
  let G := fun (i : ℕ × ℕ) (z : p.more.more.α) =>
    power i.1 i.2 z.1 * f i (p.more.more.moment z) * w z
  have hz (i : ℕ × ℕ) (hi : i ∈ s) :
      Integrable (G i) p.more.more.μ ∧ (∫ z, G i z ∂p.more.more.μ) = 0 :=
    p.more.weight_cut_zero x c hs i.1 i.2 (hlow i.1 i.2 (hf i hi).1)
      (hf i hi).2 (Nat.cast_nonneg N) (fun M hM => (size_bound f M hi).trans hM)
  change l * (∫ z, L z ∂p.more.more.μ) =
    ∫ z, power a b z.2.1 * p.more.cut x c S z ∂p.more.more.μ
  rw [conditional_swap n a b x hx c hs hr]
  have expand (z : p.more.more.α) :
      slotPoly (n+2) a b (p.more.moment z.2) * w z = l * L z + ∑ i ∈ s, G i z := by
    have h := he z.1 (p.more.more.moment z)
    change slotPoly _ _ _ (momentum z.1 + p.more.moment z.2 - momentum z.1) = _ at h
    rw [add_sub_cancel_left] at h
    rw [h,add_mul,Finset.sum_mul]
    unfold l L G power
    rw [mul_assoc]
  change _ = ∫ z, slotPoly (n+2) a b (p.more.moment z.2) * w z ∂p.more.more.μ
  simp_rw [expand]
  have hi : Integrable L p.more.more.μ := p.more.first_cut x c a b hs
  erw [integral_add (hi.const_mul _) (integrable_finsetSum s (fun i h => (hz i h).1)),
    integral_const_mul l L,integral_finsetSum s (fun i h => (hz i h).1),
    Finset.sum_eq_zero (fun i h => (hz i h).2),add_zero]

theorem limits : Limits := limits_of_action (fun n _ => slot_action n)

end Strichartz.Free.Stability.Six
