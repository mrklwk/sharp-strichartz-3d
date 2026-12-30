module

public import Strichartz.SphBook
import all Strichartz.SphBook

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The decoded boxes contain distinct supported modes in the specified
column. Hence summing over a list of boxes costs at most the column
weights, counted with their original multiplicities. -/
open Finset
namespace Strichartz.Free.Gauss.Zonal
open Cost

set_option maxHeartbeats 2000000 in
private theorem decode_test : ∀ i : Fin 81,
    (decode i.val).Nodup ∧ ∀ p ∈ decode i.val,
      2*p.1+p.2 ≤ 27 ∧ 2 ≤ 2*p.1+p.2 ∧ (p.1 ≠ 1 ∨ p.2 ≠ 0) ∧
      Cost.group p = Cost.Data.atKey (i.val%100) := by
  decide +kernel

theorem decode_bound (S : Finset R3) (z : R3 → ℂ) (i : ℕ) (hi : i < 81) :
    lsum (decode i) (sphMass S z) ≤ Cost.Data.vector (support 27) (raw S z) (i%100) := by
  obtain ⟨hn,ht⟩ := decode_test ⟨i,hi⟩
  rw [lsum_of hn,Cost.Data.vector,Cost.Data.amount]
  simp only [sphMass_raw]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => raw_nonneg S z p)
  rintro ⟨n,l⟩ h
  obtain ⟨hd,hlo,h₀,hg⟩ := ht (n,l) (List.mem_toFinset.mp h)
  exact mem_filter.mpr ⟨mem_support.mpr ⟨hd,hlo,h₀⟩,hg⟩

theorem boxes_bound (S : Finset R3) (z : R3 → ℂ) (s : List ℕ) (hs : ∀ i ∈ s, i < 81) :
    lsum (boxes s) (sphMass S z) ≤ Cost.val (Cost.Data.vector (support 27) (raw S z)) (Cost.ids s) := by
  induction s with
  | nil => simp [boxes,Cost.val,Cost.read,Cost.ids]
  | cons i s ih =>
    simp only [boxes,List.flatMap_cons,lsum,List.map_append,List.sum_append,Cost.val,Cost.ids,
      Cost.read,List.map_cons,List.sum_cons,Nat.cast_one,one_mul]
    exact add_le_add (decode_bound S z i (hs i List.mem_cons_self))
      (ih fun j hj => hs j (List.mem_cons_of_mem i hj))

end Strichartz.Free.Gauss.Zonal
