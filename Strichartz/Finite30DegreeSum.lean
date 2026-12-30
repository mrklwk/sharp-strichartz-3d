module

public import Strichartz.Finite30Packed
import all Strichartz.Finite30Packed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Collapse a rectangular binomial sum to its total degree. -/
namespace Strichartz.Med.Finite30
open Finset
set_option maxHeartbeats 1000000

private theorem choose_fiber (a b s : ℕ) :
    ∑ p ∈ ((range (a+1) ×ˢ range (b+1)).filter fun p => p.1+p.2=s),
      (a.choose p.1:ℤ)*b.choose p.2 = (a+b).choose s := by
  have hsub : ((range (a+1) ×ˢ range (b+1)).filter fun p => p.1+p.2=s) ⊆
      Finset.antidiagonal s := by
    intro p hp
    exact Finset.mem_antidiagonal.mpr (mem_filter.mp hp).2
  have he : (∑ p ∈ ((range (a+1) ×ˢ range (b+1)).filter fun p => p.1+p.2=s),
      (a.choose p.1:ℤ)*b.choose p.2) =
      ∑ p ∈ Finset.antidiagonal s, (a.choose p.1:ℤ)*b.choose p.2 := by
    apply sum_subset hsub
    intro p hp hn
    have hs := Finset.mem_antidiagonal.mp hp
    have hh : a<p.1 ∨ b<p.2 := by
      simp only [mem_filter,mem_product,mem_range,hs,and_true,not_and] at hn
      omega
    rcases hh with ha|hb
    · simp [_root_.Nat.choose_eq_zero_of_lt ha]
    · simp [_root_.Nat.choose_eq_zero_of_lt hb]
  rw [he]
  exact_mod_cast (_root_.Nat.add_choose_eq a b s).symm

theorem choose_weighted_sum (a b : ℕ) (f : ℕ→ℤ) :
    (∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
      (a.choose i:ℤ)*b.choose j*f (i+j)) =
    ∑ s ∈ range (a+b+1), ((a+b).choose s:ℤ)*f s := by
  rw [←sum_product' ]
  have hmap : ∀p∈range (a+1) ×ˢ range (b+1), p.1+p.2∈range (a+b+1) := by
    intro p hp
    simp only [mem_product,mem_range] at hp ⊢
    omega
  rw [←sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro s hs
  calc
    _ = (∑ p ∈ ((range (a+1) ×ˢ range (b+1)).filter fun p => p.1+p.2=s),
        (a.choose p.1:ℤ)*b.choose p.2)*f s := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ = _ := by rw [choose_fiber]

theorem trimmed_point (a b i j : ℕ) (ha:2≤a) (hb:2≤b) (hn:5≤a+b)
    (hi:i≤a) (hj:j≤b) (f:ℕ→ℤ)
    (hf:∀s,s<2 ∨ a+b-2<s → f s=0) :
    (if valid i j ∧ valid (a-i) (b-j) then (a.choose i:ℤ)*b.choose j*f (i+j) else 0) =
    (a.choose i:ℤ)*b.choose j*f (i+j) -
      (if i=1 ∧ j=1 then (a:ℤ)*b*f 2 else 0) -
      (if i=a-1 ∧ j=b-1 then (a:ℤ)*b*f (a+b-2) else 0) := by
  by_cases h₁ : i=1 ∧ j=1
  · obtain ⟨rfl,rfl⟩ := h₁
    have hh : ¬(1=a-1 ∧ 1=b-1) := by omega
    simp [valid,hh]
  by_cases h₂ : i=a-1 ∧ j=b-1
  · obtain ⟨rfl,rfl⟩ := h₂
    have ha' : a-(a-1)=1 := by omega
    have hb' : b-(b-1)=1 := by omega
    have hab : a-1+(b-1)=a+b-2 := by omega
    simp only [h₁,ha',hb',valid,le_refl,and_self,reduceIte,hab]
    have hca : a.choose (a-1)=a := by
      rw [←_root_.Nat.choose_symm (by omega : a-1≤a),ha']
      simp
    have hcb : b.choose (b-1)=b := by
      rw [←_root_.Nat.choose_symm (by omega : b-1≤b),hb']
      simp
    simp [hca,hcb]
  simp only [h₁,h₂,reduceIte,sub_zero]
  by_cases hv:valid i j ∧ valid (a-i) (b-j)
  · simp [hv]
  · have hh : i+j < 2 ∨ a+b-2 < i+j := by
      simp only [valid,le_max_iff,not_and_or,not_or,not_le] at hv
      rcases hv with h|h <;> omega
    simp [hv,hf (i+j) hh]



theorem trimmed_weighted_sum (a b : ℕ) (ha:2≤a) (hb:2≤b) (hn:5≤a+b)
    (f:ℕ→ℤ) (hf:∀s,s<2 ∨ a+b-2<s → f s=0) :
    (∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
      if valid i j ∧ valid (a-i) (b-j) then (a.choose i:ℤ)*b.choose j*f (i+j) else 0) =
    (∑ s ∈ range (a+b+1), ((a+b).choose s:ℤ)*f s) -
      (a:ℤ)*b*f 2 - (a:ℤ)*b*f (a+b-2) := by
  calc
    _ = ∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
      ((a.choose i:ℤ)*b.choose j*f (i+j) -
        (if i=1 ∧ j=1 then (a:ℤ)*b*f 2 else 0) -
        (if i=a-1 ∧ j=b-1 then (a:ℤ)*b*f (a+b-2) else 0)) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      exact trimmed_point a b i j ha hb hn (by have hh := mem_range.mp hi; omega)
        (by have hh := mem_range.mp hj; omega) f hf
    _ = _ := by
      simp only [sum_sub_distrib]
      rw [choose_weighted_sum]
      have ha1 : 1<a+1 := by omega
      have hb1 : 1<b+1 := by omega
      have ha2 : a-1<a+1 := by omega
      have hb2 : b-1<b+1 := by omega
      simp [ite_and,ha1,hb1,ha2,hb2]

end Strichartz.Med.Finite30
