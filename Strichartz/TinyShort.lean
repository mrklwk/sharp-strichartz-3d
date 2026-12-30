module

public import Strichartz.TinyPivot
import all Strichartz.TinyPivot

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A second elimination test for small blocks. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

open RatTest

def supportList (a b : ℕ) : List Index :=
  ((List.range (a+1)).flatMap fun i => (List.range (b+1)).map fun k => (i,k)).filter
    fun i => decide (valid i ∧ valid (other a b i) ∧ key i ≤ key (other a b i))

theorem supportList_iff (a b : ℕ) (i : Index) :
    i ∈ supportList a b ↔ i ∈ reps a b := by
  obtain ⟨i,j⟩ := i
  simp [supportList,box,reps,reach,List.mem_flatMap,List.mem_map,and_assoc]

def residual (j a b : ℕ) := fun i k =>
  diag (row j) a b i k - P a b i k - (data j).C a b i k

def quick (j a b : ℕ) :=
  sweepList (fold a b (residual j a b)) (supportList a b)

theorem quick_positive {j a b : ℕ} (h : quick j a b = true) :
    Positive ((data j).matrix (row j) a b) := by
  obtain ⟨K,hK,he⟩ := extended h
  have hk : (data j).matrix (row j) a b = fun i k => K i.val k.val := by
    funext i k
    exact (he _ ((supportList_iff a b i.val).mpr i.property)
      _ ((supportList_iff a b k.val).mpr k.property)).symm
  rw [hk]
  have hp := hK.pull (fun i : Representatives a b => i.val) (fun _ => 1)
    (show (0:ℝ) ≤ 1 by norm_num)
  simpa only [Positive,one_mul] using hp

theorem quick_good {j a b : ℕ} (h : quick j a b = true) : Good j a b := by
  intro f hf
  have he := form_nn a b (residual j a b) (quick_positive h) f hf
  unfold residual at he
  rw [form_sub,form_sub] at he
  rw [excess]
  linarith only [he]

def through (j n : ℕ) :=
  (List.range (n+1)).all fun d =>
    (List.range (d/2+1)).all fun b => quick j (d-b) b

theorem through_good {j n : ℕ} (h : through j n = true) {a b : ℕ} (hl : b ≤ a)
    (hu : a+b ≤ n) : Good j a b := by
  simp only [through,List.all_eq_true,List.mem_range] at h
  have hs := h (a+b) (by omega) b (by omega)
  rw [Nat.add_sub_cancel] at hs
  exact quick_good hs

end Strichartz.Free.Stability.Hermite.Squares
