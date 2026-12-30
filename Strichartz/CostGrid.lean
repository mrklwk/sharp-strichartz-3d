module

public import Strichartz.CostOrder
import all Strichartz.CostOrder

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Cost
abbrev Grid := List (Bag × Bag)

def rect (s t : Bag) : Bag :=
  s.flatMap (fun i => t.map fun j => ((i.1%100)*100 + j.1%100, i.2*j.2))

def cells (g : Grid) := g.flatMap (fun a => rect a.1 a.2)
def column (b : ℕ) (s : Bag) := (s.map fun i => i.2*b^(i.1%100)).sum
def encode (b : ℕ) (g : Grid) :=
  (g.map fun a => column (b^100) a.1 * column b a.2).sum

noncomputable section
variable (p : ℕ → ℝ)

def val (s : Bag) := read (fun i => p (i%100)) s
def cost (g : Grid) := (g.map fun a => val p a.1 * val p a.2).sum
def pairVal (k : ℕ) := p (k/100) * p (k%100)

theorem rect_read (s t : Bag) : read (pairVal p) (rect s t) = val p s * val p t := by
  induction s with
  | nil => simp [read,rect,val]
  | cons i s ih =>
    have he (j : ℕ) : (i.1%100*100 + j%100)/100 = i.1%100 := by omega
    have hf (j : ℕ) : (i.1%100*100 + j%100)%100 = j%100 := by omega
    simp only [rect, val, read, List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,List.map_map,Function.comp_def] at ih ⊢
    rw [ih,add_mul]
    conv => rhs; lhs; rw [← List.sum_map_mul_left]
    congr 1
    apply congrArg List.sum
    refine List.map_congr_left fun j _ => ?_
    simp only [pairVal,he,hf,Nat.cast_mul]
    ring

theorem rect_pack (s t : Bag) (b : ℕ) :
    pack b (rect s t) = column (b^100) s * column b t := by
  induction s with
  | nil => simp [pack,rect,column]
  | cons i s ih =>
    simp only [pack,rect,column,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,List.map_map,Function.comp_def] at ih ⊢
    rw [ih,add_mul]
    conv => rhs; lhs; rw [← List.sum_map_mul_left]
    congr 1
    apply congrArg List.sum
    refine List.map_congr_left fun j _ => ?_
    rw [pow_add,mul_comm (i.1%100),pow_mul]
    ring

theorem grid_read (g : Grid) : read (pairVal p) (cells g) = cost p g := by
  induction g with
  | nil => simp [cells,read,cost]
  | cons a g ih =>
    change read _ (rect a.1 a.2 ++ cells g) = val p a.1 * val p a.2 + cost p g
    rw [← ih,← rect_read]
    simp only [read,List.map_append,List.sum_append]

theorem grid_pack (g : Grid) (b : ℕ) : pack b (cells g) = encode b g := by
  induction g with
  | nil => simp [cells,pack,encode]
  | cons a g ih =>
    change pack b (rect a.1 a.2 ++ cells g) = column (b^100) a.1 * column b a.2 + encode b g
    rw [← ih,← rect_pack]
    simp only [pack,List.map_append,List.sum_append]

theorem grid_count (g : Grid) : count (cells g) = encode 1 g := by
  rw [← grid_pack]
  simp [count,pack]

theorem compare (hp : ∀ i, 0 ≤ p i) (s t : Grid)
    (hs : encode 1 s < half) (ht : encode 1 t < half)
    (h : check 10000 (encode base s) (encode base t) = true) : cost p s ≤ cost p t := by
  rw [← grid_read,← grid_read]
  exact read_le 10000 _ (fun _ => mul_nonneg (hp _) (hp _)) _ _
    (by rwa [grid_count]) (by rwa [grid_count]) (by rwa [grid_pack,grid_pack])

theorem val_append (s t : Bag) : val p (s++t) = val p s + val p t := by
  simp [val,read]
theorem cost_append (s t : Grid) : cost p (s++t) = cost p s + cost p t := by
  simp [cost]
theorem cost_single (s t : Bag) : cost p [(s,t)] = val p s * val p t := by
  simp [cost]

end
end Strichartz.Cost
