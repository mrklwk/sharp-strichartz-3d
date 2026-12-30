module

public import Strichartz.MedProfiles
import all Strichartz.MedProfiles
public import Strichartz.MedCombine
import all Strichartz.MedCombine
public import Strichartz.MedRunList
import all Strichartz.MedRunList

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # All middle-degree matrix tests as eleven Booleans

The degree interval, angular pruning and reflection are theorems.
Each surviving check uses either a scalar column or a finite integer
matrix certificate. -/
namespace Strichartz.Free.Stability.Hermite.Row
open Medium

variable (r : Row)

def centralAt (a b : Fin 208) :=
  if 15 ≤ a.val+b.val ∧ a.val+b.val < 2*r.cutoff ∧ b.val ≤ a.val ∧
      ¬Wide (r.width a.val b.val) a.val b.val then
    Med.central (Med.bin 208) (Med.exportData r) a.val b.val else true

def centralCheck := Med.allBlocks (Med.bin 208) (Med.exportData r)

theorem central_mem {a b : ℕ} (hl : 15 ≤ a+b) (hu : a+b < 2*r.cutoff) (hba : b ≤ a)
    (hw : ¬Wide (r.width a b) a b) : (a,b) ∈ Med.blocks r.cutoff := by
  have he : (a-b)^2 < Med.limit r.cutoff (a+b)*(a+b) := by
    have hw' := lt_of_not_ge hw
    have hd : a-b+b = a := by omega
    have hs : (a-b)^2+b*b+2*((a-b)*b) = a*a := by
      calc
        _ = (a-b+b)^2 := by ring
        _ = _ := by rw [hd,sq]
    have hd' : a*b = (a-b)*b+b*b := by rw [← add_mul,hd]
    have hw'' : r.width a b = 2 * Med.limit r.cutoff (a+b) := by
      unfold width Med.limit
      split <;> rfl
    rw [hw''] at hw'
    nlinarith only [hw',hs,hd']
  refine List.mem_flatMap.mpr ⟨a+b,?_,?_⟩
  · simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨hu,hl⟩
  · unfold Med.strip
    refine List.mem_map.mpr ⟨b,?_,by simp⟩
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,Nat.add_sub_cancel]
    exact ⟨by omega,he⟩

theorem central_of_check (h : r.centralCheck = true) :
    ∀ a b : Fin 208, r.centralAt a b = true := by
  intro a b
  rw [centralAt]
  split
  · next hh =>
    have hm := r.central_mem hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
    have hall : ∀ q ∈ Med.blocks r.cutoff,
        Med.central (Med.bin 208) (Med.exportData r) q.1 q.2 = true :=
      List.all_eq_true.mp h
    exact hall (a.val,b.val) hm
  · rfl

theorem matrices_of_central (hr : r.check = true) (hp : r.profile = true)
    (h : ∀ a b : Fin 208, r.centralAt a b = true) : r.Matrices := by
  have half (a b : ℕ) (hl : 15 ≤ a+b) (hu : a+b < 2*r.cutoff) (hba : b ≤ a) : r.Rect a b := by
    by_cases hw : Wide (r.width a b) a b
    · exact r.outside a b hr hp hl hu hw
    have hc := (r.ok hr).2.2.2.2.2.1
    have hi := h ⟨a,by omega⟩ ⟨b,by omega⟩
    rw [centralAt,if_pos (show 15 ≤ a+b ∧ a+b < 2*r.cutoff ∧ b ≤ a ∧ ¬Wide (r.width a b) a b
      from ⟨hl,hu,hba,hw⟩)] at hi
    exact Med.central_sound r a b 208 hr hl hi
  intro a b hl hu v
  have he : r.Rect a b := by
    rcases le_total b a with ht|ht
    · exact half a b hl hu ht
    exact r.rect_swap a b (half b a (by omega) (by omega) ht)
  exact he _ (lift_supported _ _ v)

theorem matrices_of_check (j : ℕ) (hj : j < 11) (h : (row j).centralCheck = true) :
    (row j).Matrices :=
  (row j).matrices_of_central (checked j hj) (profile_all j hj) ((row j).central_of_check h)

end Strichartz.Free.Stability.Hermite.Row
