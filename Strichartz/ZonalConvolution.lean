module

public import Strichartz.ZonalCos
import all Strichartz.ZonalCos

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Bound the truncated convolution after collecting all degrees ≥ 46 in one bin. -/

noncomputable section
open Finset

namespace Strichartz.Free.Gauss.Zonal

private theorem diagonal (N r : ℕ) (hr : r ≤ N) (u : ℕ → ℝ) :
    (∑ i ∈ range (r+1), u i * u (r-i)) =
      ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), if i+j = r then u i * u j else 0 := by
  have hsub : range (r+1) ⊆ range (N+1) := range_mono (by omega)
  rw [← sum_subset hsub (f := fun i => ∑ j ∈ range (N+1),
      if i+j = r then u i * u j else 0)]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hm : r-i ∈ range (N+1) := mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem (r-i) hm]
    · rw [if_pos (by omega : i+(r-i) = r)]
    · intro j _ hj
      rw [if_neg (by omega : i+j ≠ r)]
  · intro i _ hi
    simp only [mem_range] at hi
    exact sum_eq_zero fun j _ => if_neg (by omega)

private theorem swap3 (s t u : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, f x y z) = ∑ y ∈ t, ∑ z ∈ u, ∑ x ∈ s, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_comm

private theorem swap4 (s : Finset ℕ) (t : ℕ → Finset ℕ) (u v : Finset ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t a, ∑ i ∈ u, ∑ j ∈ v, f a b i j) =
      ∑ i ∈ u, ∑ j ∈ v, ∑ a ∈ s, ∑ b ∈ t a, f a b i j := by
  simp_rw [swap3 (t _) u v]
  rw [swap3 s u v]

theorem conv_bound (N d : ℕ) (u : ℕ → ℝ) (h : ∀ i, 0 ≤ u i)
    (hz : ∀ i < 2, u i = 0) :
    (∑ r ∈ range (N+1) with min r 46 = d, ∑ i ∈ range (r+1), u i * u (r-i)) ≤
    ∑ a ∈ Icc 2 46, ∑ b ∈ Icc 2 46 with min (a+b) 46 = d,
      (∑ i ∈ range (N+1) with min i 46 = a, u i) *
      (∑ j ∈ range (N+1) with min j 46 = b, u j) := by
  let T := (range (N+1)).filter (fun r => min r 46 = d)
  let I := range (N+1)
  let B (a : ℕ) := (Icc 2 46).filter fun b => min (a+b) 46 = d
  let v (i a : ℕ) := if min i 46 = a then u i else 0
  have hv (i a : ℕ) : 0 ≤ v i a := by unfold v; split <;> simp [h]
  have hb (a : ℕ) :
      (∑ i ∈ range (N+1) with min i 46 = a, u i) = ∑ i ∈ I, v i a := by
    rw [sum_filter]
  refine le_trans (le_of_eq (sum_congr (s₁ := T) rfl
    (fun r hr => diagonal N r (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hr).1)) u))) ?_
  simp only [hb,sum_mul_sum]
  rw [swap3,swap4 (Icc 2 46) B]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hp (a b : ℕ) := mul_nonneg (hv i a) (hv j b)
  have hg (a : ℕ) := sum_nonneg (s := B a) fun b _ => hp a b
  have hh := sum_nonneg (s := Icc 2 46) fun a _ => hg a
  by_cases hr : i+j ∈ T
  · rw [sum_eq_single_of_mem (i+j) hr (fun r _ hn => if_neg (Ne.symm hn)),if_pos rfl]
    rcases lt_or_ge i 2 with hi|hi
    · rw [hz i hi,zero_mul]
      exact hh
    rcases lt_or_ge j 2 with hj|hj
    · rw [hz j hj,mul_zero]
      exact hh
    have ha : min i 46 ∈ Icc 2 46 := mem_Icc.mpr (by omega)
    have ht := (mem_filter.mp hr).2
    have hc : min j 46 ∈ B (min i 46) := mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega⟩
    refine le_trans ?_ (single_le_sum (fun a _ => hg a) ha)
    refine le_trans ?_ (single_le_sum (fun b _ => hp (min i 46) b) hc)
    simp [v]
  · rw [sum_eq_zero (fun r hr' => if_neg (show i+j ≠ r from fun he => hr (he.symm ▸ hr')))]
    exact hh

end Strichartz.Free.Gauss.Zonal
