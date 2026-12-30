module

public import Strichartz.MedOutside
import all Strichartz.MedOutside

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reflection in the two circular coordinates. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Row
open Finset Medium
open scoped Classical

variable (r : Row) (a b : ℕ)

theorem z_swap : r.z (a,b) = r.z (b,a) := by
  simp only [z,x,read_swap r a b,p_swap a b]

theorem diag_swap (i : Index) :
    r.diagWeight b a i.swap = r.diagWeight a b i := by
  rcases i with ⟨k,l⟩
  have he : endRow b a (l,k) ↔ endRow a b (k,l) := by
    simp only [endRow,Prod.mk.injEq, and_comm]
  simp only [diagWeight,Prod.swap_prod_mk,he,z_swap r b a,interior,x,h,other,
    read_swap r l k,read_swap r (b-l) (a-k)]

theorem swap_sum {α : Type} [AddCommMonoid α] (f : Index → α) :
    ∑ i ∈ box b a, f i = ∑ i ∈ box a b, f i.swap := by
  rw [box,box,sum_product,sum_product,sum_comm]
  rfl

theorem square_swap (f : Index → ℂ) (i : Index) :
    square (fun j => f j.swap) b a i.swap = square f a b i := by
  rfl

theorem proj_swap (f : Index → ℂ) :
    projected b a (square (fun j => f j.swap) b a) = projected a b (square f a b) := by
  have he : cols b a = cols a b := by rw [cols,cols,min_comm]
  rw [projected,projected,he]
  refine sum_congr rfl fun t _ => ?_
  rw [swap_sum a b]
  simp only [square_swap,Z,Prod.fst_swap,Prod.snd_swap,mul_comm (R b _ _)]

theorem rect_swap (h : r.Rect b a) : r.Rect a b := by
  intro f hf
  have hs : supported (fun j => f j.swap) := by
    rintro ⟨k,l⟩ hi hl
    exact hf (l,k) (by simp only [ne_eq,Prod.mk.injEq] at *; tauto)
      (by dsimp only at *; omega)
  have ht := h _ hs
  rw [proj_swap a b f,swap_sum a b] at ht
  simpa only [square_swap,diag_swap] using ht

end Strichartz.Free.Stability.Hermite.Row
