module

public import Strichartz.TinyFlip
import all Strichartz.TinyFlip

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reflection reduces the number of required rational tests from
120 to 64 for each row. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000


def mirror (f : Index → ℂ) (i : Index) := f i.swap

theorem u_mirror (f : Index → ℂ) : u (mirror f) = mirror (u f) := by
  funext i
  simp only [u,mirror,scale,fac,Prod.fst_swap,Prod.snd_swap,mul_comm]

theorem mirror_support (f : Index → ℂ) (hf : supported f) : supported (mirror f) := by
  rintro ⟨k,l⟩ hi hl
  exact hf (l,k) (by simp only [ne_eq,Prod.mk.injEq] at *; tauto)
    (by dsimp only at *; omega)

theorem D_eq (r : Row) (a b : ℕ) (i : Index) (h : (a,b) ≠ (0,0)) :
    (D r a b i:ℝ) = r.diagWeight a b i := by
  rw [D,if_neg h]
  unfold Row.diagWeight endRow
  split_ifs <;> simp [Row.iq_cast,Row.zq_cast]

theorem D_flip (r : Row) (a b : ℕ) (i : Index) :
    (D r b a i.swap:ℝ) = (D r a b i:ℝ) := by
  by_cases h : (a,b) = (0,0)
  · simp only [Prod.mk.injEq] at h
    simp [h.1,h.2,D]
  rw [D_eq r b a _ (by simp only [ne_eq,Prod.mk.injEq] at *; tauto),D_eq r a b i h]
  exact r.diag_swap a b i

theorem excess_flip (r : Row) (a b : ℕ) (f : Index → ℂ) :
    r.excess (mirror f) (b,a) = r.excess f (a,b) := by
  rw [excess,excess,←projection,←projection,form_diag,form_diag,Row.swap_sum a b]
  unfold mirror
  simp only [Row.proj_swap,Row.square_swap,D_flip]

theorem form_flip (j a b : ℕ) (f : Index → ℂ) :
    form b a (square (u (mirror f)) b a) ((data j).C b a) =
      form a b (square (u f) a b) ((data j).C a b) := by
  rw [u_mirror,form,form,Row.swap_sum a b]
  refine sum_congr rfl fun i _ => ?_
  rw [Row.swap_sum a b]
  unfold mirror
  simp only [Row.square_swap,C_flip]

def Good (j a b : ℕ) := ∀ (f : Index → ℂ), supported f →
  (row j).excess f (a,b) + form a b (square (u f) a b) ((data j).C a b) ≤ 0

theorem Good.flip {j a b : ℕ} (h : Good j b a) : Good j a b := by
  intro f hf
  simpa only [excess_flip,form_flip] using h _ (mirror_support f hf)

theorem Good.of_test {j a b : ℕ} (h : (data j).test (row j) a b = true) : Good j a b :=
  (data j).single (row j) a b h

theorem tiny_of_ordered (j : Fin 11) (h : ∀ a b : ℕ, b ≤ a → a+b ≤ 14 → Good j.val a b) :
    (row j.val).Tiny := by
  intro v t _
  let f := lift 14 14 v
  have hf := lift_supported 14 14 v
  have hp := (data j).positive (row j) (boundary j j.isLt) f hf ((∑ i ∈ box 14 14,y f i)+t)
  have hs (u : Index) (hu : u ∈ Row.small) : Good j u.1 u.2 := by
    simp only [Row.small,mem_filter] at hu
    rcases le_total u.2 u.1 with he|he
    · exact h _ _ he hu.2
    · exact (h _ _ he (by omega)).flip
  have ht := sum_nonpos (s:=Row.small) (fun u hu => hs u hu f hf)
  rw [sum_add_distrib] at ht
  dsimp only
  change _ ≤ (row j).corr f ((∑ i ∈ box 14 14,y f i)+t)
  linarith only [hp,ht]

end Strichartz.Free.Stability.Hermite.Squares
