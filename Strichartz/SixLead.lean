module

public import Strichartz.SixLeadCoord
import all Strichartz.SixLeadCoord

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Polynomial triangularity of the conditional moment

The total phase M stays fixed as the phase of one slot is subtracted.
The component of total degree a + b has the exact coefficient slotEntry.
-/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.Six
namespace Lead

def factor (k a b j : ℕ) : ℂ :=
  (a.choose j:ℂ)*(b.choose j:ℂ) / ((k-2+j).choose j:ℂ)

def part (k a b j : ℕ) : Fn :=
  (factor k a b j * (((k:ℂ)-1)/k)^j) • ((W k)^(a-j)*(B k)^(b-j)*(S k)^j)

def coeff (k a b j : ℕ) : ℂ :=
  (-1/(k:ℂ))^(a+b) * (factor k a b j * (1-(k:ℂ)^2)^j)

theorem part_top (k a b j : ℕ) (hk : 2 ≤ k) (hja : j ≤ a) (hjb : j ≤ b) :
    Top a b (coeff k a b j) (part k a b j) := by
  have hn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := ((((W_top k).pow (a-j)).mul ((B_top k).pow (b-j))).mul ((S_top k hk).pow j)).scale
    (factor k a b j * (((k:ℂ)-1)/k)^j)
  simp only [one_mul,zero_mul,add_zero,zero_add,Nat.sub_add_cancel hja,Nat.sub_add_cancel hjb] at h
  have hprod : (((k:ℂ)-1)/k)^j * (-((k:ℂ)+1)/k)^j =
      (-1/(k:ℂ))^j * (-1/(k:ℂ))^j * (1-(k:ℂ)^2)^j := by
    rw [← mul_pow,← mul_pow,← mul_pow]
    congr 1
    field_simp
    ring
  have hp : (-1/(k:ℂ))^(a+b) =
      ((-1/(k:ℂ))^(a-j)*(-1/(k:ℂ))^j) * ((-1/(k:ℂ))^(b-j)*(-1/(k:ℂ))^j) := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel hja,Nat.sub_add_cancel hjb,pow_add]
  unfold part
  convert h using 1
  unfold coeff
  rw [hp]
  calc
    _ = factor k a b j * (-1/(k:ℂ))^(a-j) * (-1/(k:ℂ))^(b-j) *
        ((-1/(k:ℂ))^j * (-1/(k:ℂ))^j * (1-(k:ℂ)^2)^j) := by ring
    _ = _ := by rw [← hprod]; ring

theorem sum_coeff (k a b : ℕ) :
    (∑ j ∈ range (min a b+1), coeff k a b j) =
    (slotEntry k (a+b) (min a b) : ℂ) := by
  unfold slotEntry
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold coeff factor
  rcases le_total a b with hab|hba
  · rw [min_eq_left hab,Nat.add_sub_cancel_left]
    ring
  · rw [min_eq_right hba,Nat.add_sub_cancel]
    ring

theorem sum_part (k a b : ℕ) :
    (∑ j ∈ range (min a b+1), part k a b j) =
    fun z : Plane₂ × Phase => slotPoly k a b (z.2 - momentum z.1) := by
  funext z
  simp only [Finset.sum_apply]
  rw [slotPoly,momentPoly]
  apply sum_congr rfl
  intro j _
  simp only [part,factor,W,B,S,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply]
  ring

theorem slot_top (k a b : ℕ) (hk : 2 ≤ k) :
    Top a b (slotEntry k (a+b) (min a b) : ℂ)
      (fun z : Plane₂ × Phase => slotPoly k a b (z.2 - momentum z.1)) := by
  rw [← sum_part,← sum_coeff]
  apply Top.sum
  intro j hj
  have hj' := le_min_iff.mp (Nat.le_of_lt_succ (mem_range.mp hj))
  exact part_top k a b j hk hj'.1 hj'.2

end Lead
open Lead

theorem slot_lead (k a b : ℕ) (hk : 2 ≤ k) :
    ∃ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → Phase → ℂ),
    (∀ i ∈ s, i.1+i.2 < a+b ∧ Measurable (f i)) ∧
    ∀ (x : Plane₂) (M : Phase), slotPoly k a b (M-momentum x) =
      (↑(slotEntry k (a+b) (min a b)):ℂ)*(zeta x^a * conj (zeta x)^b) +
      ∑ i ∈ s, (zeta x^i.1 * conj (zeta x)^i.2)* f i M := by
  obtain ⟨f,hf,he⟩ := low_expand (slot_top k a b hk)
  refine ⟨indices (a+b),f,fun i hi => ⟨(mem_indices i).mp hi,hf i⟩,fun x M => ?_⟩
  specialize he (x,M)
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at he
  exact sub_eq_iff_eq_add'.mp he

end Strichartz.Free.Stability.Six
