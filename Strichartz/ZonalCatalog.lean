module

public import Strichartz.CostPartition
import all Strichartz.CostPartition

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
namespace Strichartz.Free.Gauss.Zonal
open Spectrum Finset Cost Cost.Data

def capped (d : ℕ) := min d 46
def bag (d : ℕ) : Cost.Bag :=
  Cost.ids ((Cost.Data.modes.filter fun m => 2*m.n+m.l == d).map Cost.Mode.i)

theorem group_degree (p : Cost.Index) :
    2*(Cost.group p).1+(Cost.group p).2 = capped (2*p.1+p.2) := by
  obtain ⟨n,l⟩ := p
  simp only [Cost.group,capped]
  split
  · omega
  · split <;> dsimp only <;> omega

theorem group_bag (S : Finset Cost.Index) (w : Cost.Index → ℝ)
    (h : ∀ p ∈ S, Allowed p.1 p.2) (d : ℕ) :
    Cost.val (vector S w) (bag d) = ∑ p ∈ S with capped (2*p.1+p.2) = d, w p := by
  let F := fun p : Cost.Index => if 2*p.1+p.2 = d then amount S w p else 0
  have he : (∑ p ∈ S with capped (2*p.1+p.2) = d, w p) = (keys.map F).sum := by
    rw [sum_filter,← sum_fiberwise_of_maps_to (s := S) (t := keys.toFinset) (g := group)
      (fun i hi => List.mem_toFinset.mpr (represented i (h i hi))),← List.sum_toFinset _ unique]
    refine sum_congr rfl fun p _ => ?_
    unfold F amount
    split
    · next he =>
        refine sum_congr rfl fun i hi => ?_
        rw [← group_degree,(mem_filter.mp hi).2,if_pos he]
    · next he =>
        refine sum_eq_zero fun i hi => ?_
        rw [← group_degree,(mem_filter.mp hi).2,if_neg he]
  rw [he]
  have hl (m : Mode) (hm : m ∈ modes) : m.i < 100 := by
    exact List.mem_range.mp (labels ▸ (List.mem_map_of_mem (f := Mode.i) hm))
  have hl' (s : List Mode) (hs : ∀ m ∈ s, m ∈ modes) :
      Cost.val (vector S w) (ids ((s.filter fun m => 2*m.n+m.l == d).map Mode.i)) =
      ((s.map Mode.key).map F).sum := by
    induction s with
    | nil => simp [Cost.val,Cost.read,ids]
    | cons m s ih =>
      have hh := hs m List.mem_cons_self
      specialize ih (fun j hj => hs j (List.mem_cons_of_mem m hj))
      by_cases hd : 2*m.n+m.l = d
      · simp only [List.filter_cons,beq_iff_eq,hd,↓reduceIte,List.map_cons,List.sum_cons]
        simp only [Cost.val,Cost.read,ids,List.map_cons,List.sum_cons,Nat.cast_one,one_mul,
          Nat.mod_eq_of_lt (hl m hh),vector,indexed m hh] at ih ⊢
        rw [ih]
        simp [F,Mode.key,hd]
      · simp only [List.filter_cons,beq_iff_eq,hd,↓reduceIte,List.map_cons,List.sum_cons]
        rw [ih]
        simp [F,Mode.key,hd]
  exact hl' modes (fun _ ha => ha)

end Strichartz.Free.Gauss.Zonal
