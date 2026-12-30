module

public import Strichartz.FourBlockLocal
import all Strichartz.FourBlockLocal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exchange of planes and simultaneous use of all four disjoint layers. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset

theorem outside (a b : ℕ) (u : ℕ → ℂ) {i : Index} (hi : i ∉ box a b) :
    synthesis a b u i = 0 := by
  apply sum_eq_zero
  intro r _
  simp only [box,mem_product,mem_range_succ_iff] at hi
  rcases lt_or_ge a i.1 with h|h
  · simp [Z,R,Nat.choose_eq_zero_of_lt h]
  have h' : b < i.2 := by omega
  simp [Z,R,Nat.choose_eq_zero_of_lt h']

theorem exchange (a b : ℕ) (u : ℕ → ℂ) {i : Index} (hi : i ∈ box a b) :
    synthesis a b u (other a b i) = synthesis a b u i := by
  apply sum_congr rfl
  intro r _
  have h : Z a b (other a b i) r = Z a b i r := by
    have he := W_rev (t := (a,b)) hi (r,r)
    rw [show (r,r).1+(r,r).2 = 2*r by simp [two_mul],pow_mul] at he
    norm_num at he
    exact he
  rw [h]

def layer (a b j : ℕ) := (box a b).filter (fun i => i.1+i.2=j)

theorem layer_eq (a b j : ℕ) (u : ℕ → ℂ) :
    ∑ i ∈ layer a b j, ‖synthesis a b u i‖^2 = energy a b j u := by
  refine sum_subset (fun i hi => mem_antidiagonal.mpr (mem_filter.mp hi).2) ?_
  intro i hi h
  have ht : i ∉ box a b := fun hh => h (mem_filter.mpr ⟨hh,mem_antidiagonal.mp hi⟩)
  simp [outside a b u ht]

theorem layer_exchange (a b j : ℕ) (hj : j ≤ a+b) (u : ℕ → ℂ) :
    energy a b (a+b-j) u = energy a b j u := by
  rw [← layer_eq,← layer_eq]
  have h : ∀ k l, k+l=a+b → ∀ i ∈ layer a b k, other a b i ∈ layer a b l := by
    simp only [layer,mem_filter,other,box,mem_product,mem_range_succ_iff]
    intros
    omega
  have h' : ∀ k, ∀ i ∈ layer a b k, other a b (other a b i) = i := by
    intro k i hi
    simp only [layer,mem_filter,box,mem_product,mem_range_succ_iff] at hi
    simp [other,Nat.sub_sub_self hi.1.1,Nat.sub_sub_self hi.1.2]
  exact sum_nbij' (other a b) (other a b) (h _ _ (by omega)) (h _ _ (by omega))
    (h' _) (h' _) (fun i hi => by rw [exchange a b u (mem_filter.mp hi).1])

def forbidden (a b : ℕ) :=
  (box a b).filter fun i => i.1+i.2=1 ∨ i.1+i.2=2 ∨ i.1+i.2=a+b-1 ∨ i.1+i.2=a+b-2

theorem disjoint_sum (a b : ℕ) (hn : 5 ≤ a+b) (u : ℕ → ℂ) :
    (∑ i ∈ forbidden a b, ‖synthesis a b u i‖^2) =
      2*(energy a b 1 u + energy a b 2 u) := by
  rw [two_mul]
  conv_rhs => rhs;rw [← layer_exchange a b 1 (by omega),← layer_exchange a b 2 (by omega)]
  simp only [← layer_eq,layer,forbidden,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> first | omega | ring

end Strichartz.Free.Stability.Hermite.Four
