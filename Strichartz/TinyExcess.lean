module

public import Strichartz.TinyProjection
import all Strichartz.TinyProjection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Identification of the low-degree excess, including the ground block. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

theorem charge (r : Row) (f : Index → ℂ) (a b : ℕ) (i : Index) (hi : i ∈ box a b) :
    r.charge f (i,other a b i) =
      ‖square f a b i‖^2 - (D r a b i:ℝ) * ‖square f a b i‖^2 := by
  by_cases hn : (a,b)=(0,0)
  · simp only [Prod.mk.injEq] at hn
    have he : i=(0,0) := by
      simp only [box,mem_product,mem_range] at hi
      ext <;> omega
    simp [hn.1,hn.2,he,Row.charge,Row.cross,Row.pair,y,D,other]
  by_cases he : i=(0,0) ∨ i=(a,b)
  · rw [D,if_neg hn,if_pos he]
    rcases he with rfl|rfl <;>
      simp [Row.charge,ground,y,Row.pair,Row.cross,other,square,hn,r.zq_cast] <;> ring
  rw [D,if_neg hn,if_neg he]
  simp only [box,mem_product,mem_range] at hi
  have h1 : i ≠ (0,0) := fun h => he (.inl h)
  have h2 : other a b i ≠ (0,0) := by
    have hh : i ≠ (a,b) := fun h => he (.inr h)
    simp only [other,ne_eq,Prod.mk.injEq]
    simp only [ne_eq,Prod.ext_iff] at hh
    omega
  simp only [Row.charge,ground,y,Row.pair,Row.cross,square,norm_mul,if_neg h1,if_neg h2,
    Rat.cast_add,Rat.cast_one,r.iq_cast,Row.interior,Row.h₀]
  ring

theorem excess (r : Row) (f : Index → ℂ) (a b : ℕ) :
    r.excess f (a,b) = form a b (square (u f) a b) (P a b) -
      form a b (square (u f) a b) (diag r a b) := by
  unfold Row.excess comp
  dsimp only
  rw [sum_congr rfl (charge r f a b),sum_sub_distrib,projection,form_diag]
  ring

end Strichartz.Free.Stability.Hermite.Squares
