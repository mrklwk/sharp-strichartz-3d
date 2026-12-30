module

public import Strichartz.TinyProjection
import all Strichartz.TinyProjection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Passing from ordered to unordered pairs before the positivity test. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000


def key (i : Index) := Nat.pair i.1 i.2

theorem key_injective : Function.Injective key := by
  intro i j h
  exact Prod.ext (Nat.pair_eq_pair.mp h).1 (Nat.pair_eq_pair.mp h).2

variable (a b : ℕ)

def reach := (box a b).filter (fun i => valid i ∧ valid (other a b i))
def reps := (reach a b).filter (fun i => key i ≤ key (other a b i))
def orbit (i : Index) : Finset Index := {i,other a b i}

theorem reflect {i : Index} (hi : i ∈ box a b) : other a b (other a b i) = i := by
  simp only [box,mem_product,mem_range] at hi
  ext <;> simp only [other] <;> omega

theorem reflect_mem {i : Index} (hi : i ∈ reach a b) : other a b i ∈ reach a b := by
  obtain ⟨hm,hu,hv⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨other_mem _,hv,by rw [reflect a b hm]; exact hu⟩

theorem orbit_eq : (reps a b).biUnion (orbit a b) = reach a b := by
  ext i
  rw [mem_biUnion]
  constructor
  · rintro ⟨k,hk,hi⟩
    have hh := (mem_filter.mp hk).1
    simp only [orbit,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact hh
    · exact reflect_mem a b hh
  · intro hi
    rcases le_total (key i) (key (other a b i)) with h|h
    · exact ⟨i,mem_filter.mpr ⟨hi,h⟩,by simp [orbit]⟩
    refine ⟨other a b i,mem_filter.mpr ⟨reflect_mem a b hi,?_⟩,?_⟩
    · rwa [reflect a b (mem_filter.mp hi).1]
    · simp [orbit,reflect a b (mem_filter.mp hi).1]

theorem separate : (reps a b : Set Index).PairwiseDisjoint (orbit a b) := by
  intro i hi j hj hne
  obtain ⟨hi,hli⟩ := mem_filter.mp (show i ∈ reps a b from hi)
  obtain ⟨hj,hlj⟩ := mem_filter.mp (show j ∈ reps a b from hj)
  have ei := reflect a b (mem_filter.mp hi).1
  have ej := reflect a b (mem_filter.mp hj).1
  rw [Function.onFun,disjoint_left]
  intro k hki hkj
  apply hne
  simp only [orbit,mem_insert,mem_singleton] at hki hkj
  rcases hki with rfl|rfl <;> rcases hkj with hh|hh
  · exact hh
  · rw [hh,ej] at hli
    exact key_injective (le_antisymm (by rw [hh]; exact hli) (by rw [hh]; exact hlj))
  · rw [←hh,ei] at hlj
    exact key_injective (le_antisymm (by rw [←hh]; exact hli) (by rw [←hh]; exact hlj))
  · rw [←ei,hh,ej]

theorem restricted (F : Index → ℝ) (h : ∀ i ∈ box a b, F i ≠ 0 → valid i ∧ valid (other a b i)) :
    ∑ i ∈ box a b, F i = ∑ i ∈ reps a b, ∑ j ∈ orbit a b i, F j := by
  rw [←sum_biUnion (separate a b),orbit_eq]
  exact (sum_filter_of_ne h).symm

end Strichartz.Free.Stability.Hermite.Squares
