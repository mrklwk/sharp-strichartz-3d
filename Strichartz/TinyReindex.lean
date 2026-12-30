module

public import Strichartz.TinyData
import all Strichartz.TinyData

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reindex the Gram form by total degree in each circular variable. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

set_option maxRecDepth 4000

def total (p q : Pair) : Index := (p.1.1+q.2.1,p.1.2+q.2.2)

def balanced (p q : Pair) : Prop := p.1.1+q.2.1=q.1.1+p.2.1 ∧
  p.1.2+q.2.2=q.1.2+p.2.2 ∧ total p q ∈ Row.small

instance (p q : Pair) : Decidable (balanced p q) := by unfold balanced; infer_instance

theorem Data.balanced_of_ne (g : Data) (p q : Pair)
    (h : g.H (some p) (some q) ≠ 0) : balanced p q := by
  have hp : active p := by by_contra hh; exact h (g.zero hh _)
  have hq : active q := by by_contra hh; exact h ((g.symm _ _).trans (g.zero hh _))
  have hd : diff (some p) = diff (some q) := by
    by_contra he
    exact h (if_neg he)
  simp only [active] at hp hq
  simp only [diff,Prod.mk.injEq] at hd
  rw [delta_iff (by omega) (by omega) (by omega) (by omega),
    delta_iff (by omega) (by omega) (by omega) (by omega)] at hd
  simp only [balanced,total,Row.small,mem_filter,box,mem_product,mem_range]
  omega

def pack (t : Index) (p : Pair) : Pair × Pair :=
  (p,(other t.1 t.2 p.2,other t.1 t.2 p.1))

abbrev bundle (t : Index) := box t.1 t.2 ×ˢ box t.1 t.2

set_option linter.constructorNameAsVariable false in
theorem regroup (F : Pair → Pair → ℝ) (h : ∀ p q, F p q ≠ 0 → balanced p q) :
    (∑ p ∈ pairs, ∑ q ∈ pairs, F p q) =
      ∑ t ∈ Row.small, ∑ i ∈ box t.1 t.2, ∑ k ∈ box t.1 t.2,
        F (i,k) (other t.1 t.2 k,other t.1 t.2 i) := by
  let S := (pairs ×ˢ pairs).filter (fun p => balanced p.1 p.2)
  have e : (∑ p ∈ pairs, ∑ q ∈ pairs, F p q) = ∑ x ∈ S, F x.1 x.2 := by
    rw [← sum_product']
    symm
    rw [sum_filter]
    apply sum_congr rfl
    intro x hx
    split
    · rfl
    · next he => exact (not_ne_iff.mp (mt (h x.1 x.2) he)).symm
  rw [e]
  symm
  simp_rw [← sum_product']
  rw [sum_sigma' (σ:=fun _ => Pair)]
  refine sum_bij' (fun a _ => pack a.1 a.2)
    (fun b _ => ⟨total b.1 b.2,b.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_sigma,Row.small,mem_filter,box,mem_product,mem_range] at ha
    simp only [S,pairs,base,mem_filter,pack,balanced,total,Row.small,other,box,
      mem_product,mem_range]
    omega
  · intro b hb
    simp only [S,pairs,base,mem_filter,balanced,total,Row.small,box,mem_product,mem_range] at hb
    simp only [mem_sigma,total,Row.small,mem_filter,box,mem_product,mem_range]
    omega
  · rintro ⟨t,p⟩ ha
    simp only [mem_sigma,mem_product,box,mem_range] at ha
    have he : total (pack t p).1 (pack t p).2 = t := by
      ext <;> simp only [total,pack,other] <;> omega
    change (⟨total (pack t p).1 (pack t p).2,p⟩ : Σ _ : Index, Pair) = ⟨t,p⟩
    rw [he]
  · intro b hb
    simp only [S,pairs,base,mem_filter,balanced,total,Row.small,box,mem_product,mem_range] at hb
    change pack (total b.1 b.2) b.1 = b
    ext <;> simp only [pack,total,other] <;> omega
  · intros; rfl

end Strichartz.Free.Stability.Hermite.Squares
