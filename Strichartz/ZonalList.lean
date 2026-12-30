module

public import Strichartz.ZonalCatalog
import all Strichartz.ZonalCatalog

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Identify the ordered pairs in all nineteen tail entries. -/
noncomputable section
namespace Strichartz.Free.Gauss.Zonal
open Finset Real
private def sourceList := List.range' 2 45
private def targetList := List.range' 28 19
private def grid (d : ℕ) : Cost.Grid :=
  sourceList.flatMap fun i =>
    (sourceList.filter fun j => capped (i+j) == d).map fun j => (bag i, bag j)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pair_check :
    (Cost.Data.tails.map (fun t => (t.g, Cost.ids t.c))) =
      targetList.map (fun d => (grid d,bag d)) := by decide +kernel

private theorem source_eq : sourceList.toFinset = Icc 2 46 := by decide +kernel
private theorem target_eq : targetList.toFinset = Icc 28 46 := by decide +kernel

private theorem cost_eq (p : ℕ → ℝ) (d : ℕ) :
    Cost.cost p (grid d) =
      ∑ i ∈ Icc 2 46, ∑ j ∈ Icc 2 46 with capped (i+j) = d,
        Cost.val p (bag i) * Cost.val p (bag j) := by
  have hn : sourceList.Nodup := List.nodup_range' 1
  rw [← source_eq,List.sum_toFinset _ hn,Cost.cost,grid,List.map_flatMap]
  have flatten (s : List ℕ) (f : ℕ → List ℝ) : (s.flatMap f).sum = (s.map fun i => (f i).sum).sum := by
    induction s with
    | nil => rfl
    | cons a s ih => simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]
  rw [flatten]
  apply congrArg List.sum
  refine List.map_congr_left fun i _ => ?_
  have hfilter : (sourceList.filter (fun j => capped (i+j) == d)).toFinset =
      sourceList.toFinset.filter (fun j => capped (i+j) = d) := by
    ext j
    simp
  rw [← hfilter,List.sum_toFinset _ (hn.filter _),List.map_map]
  rfl

private def priced (p : ℕ → ℝ) (row : Cost.Grid × Cost.Bag) :=
  √(47/50 * (Cost.cost p row.1 * Cost.val p row.2))

theorem list_eq (p : ℕ → ℝ) :
    (Cost.Data.tails.map (Cost.Tail.term p)).sum =
      ∑ d ∈ Icc 28 46, √(47/50 * ((∑ i ∈ Icc 2 46, ∑ j ∈ Icc 2 46 with capped (i+j) = d,
        Cost.val p (bag i)*Cost.val p (bag j))*Cost.val p (bag d))) := by
  have hn : targetList.Nodup := List.nodup_range' 1
  have he := congrArg (List.map (priced p)) pair_check
  rw [List.map_map,List.map_map] at he
  rw [← target_eq,List.sum_toFinset _ hn]
  apply congrArg List.sum
  refine Eq.trans he ?_
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply,priced,cost_eq]

end Strichartz.Free.Gauss.Zonal
