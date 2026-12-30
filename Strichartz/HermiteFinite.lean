module

public import Strichartz.HermiteSum
import all Strichartz.HermiteSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A scalar quartic test through degree fourteen and ordinary diagonal
matrix tests for degrees fifteen through 1943. These are definitions of
the remaining checks, not assertions that they have passed. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset
open scoped Classical

def supported (f : Index → ℂ) :=
  ∀ i, i ≠ (0,0) → max i.1 i.2 < 2 → f i = 0

def ground (f : Index → ℂ) (i : Index) :=
  if i = (0,0) then ‖f (0,0)‖^2 else 0

def square (f : Index → ℂ) (a b : ℕ) (i : Index) := f i * f (other a b i)

def comp (f : Index → ℂ) (t : Index) :=
  (∑ i ∈ box t.1 t.2, ‖square f t.1 t.2 i‖^2) - projected t.1 t.2 (square f t.1 t.2)

namespace Row

def pair (r : Row) (f : Index → ℂ) (t : Index × Index) :=
  envelope r.l r.lo r.hi (r.x t.1+r.x t.2)*y f t.1*y f t.2

def charge (r : Row) (f : Index → ℂ) (t : Index × Index) :=
  ground f t.1 * (r.z t.2*y f t.2) + r.z t.1*y f t.1 * ground f t.2 -
    r.pair f t + r.cross f t

def excess (r : Row) (f : Index → ℂ) (t : Index) :=
  (∑ i ∈ box t.1 t.2, r.charge f (i,other t.1 t.2 i)) - comp f t

def small := (box 14 14).filter (fun i => i.1+i.2 ≤ 14)

def Quartic (r : Row) :=
  ∀ (f : Index → ℂ), supported f → ∀ s : ℝ, (∑ i ∈ box 14 14, y f i) ≤ s →
    ∑ t ∈ small, r.excess f t ≤ r.corr f s

def Middle (r : Row) :=
  ∀ (a b : ℕ), 15 ≤ a+b → a+b < 1944 → ∀ (f : Index → ℂ), supported f →
    projected a b (square f a b) ≤
      ∑ i ∈ box a b, r.diagWeight a b i * ‖square f a b i‖^2

theorem charge_eq (r : Row) (f : Index → ℂ) (a b : ℕ) (hn : 15 ≤ a+b)
    (i : Index) (hi : i ∈ box a b) :
    r.charge f (i,other a b i) =
      ‖square f a b i‖^2 - r.diagWeight a b i * ‖square f a b i‖^2 := by
  have hn' : (a,b) ≠ (0,0) := by simp; omega
  by_cases he : endRow a b i
  · rw [diagWeight,if_pos he]
    rcases he with rfl|rfl <;>
      simp [charge,ground,y,pair,cross,other,square,hn'] <;> ring
  rw [diagWeight,if_neg he]
  simp only [box,mem_product,mem_range] at hi
  have h1 : i ≠ (0,0) := fun h => he (.inl h)
  have h2 : other a b i ≠ (0,0) := by
    have hh : i ≠ (a,b) := fun h => he (.inr h)
    simp only [other,ne_eq,Prod.mk.injEq]
    simp only [ne_eq,Prod.ext_iff] at hh
    omega
  simp only [charge,ground,y,pair,cross,square,norm_mul,if_neg h1,if_neg h2,interior,h₀]
  ring

theorem excess_nonpos (r : Row) (hr : r.check=true) (hm : r.Middle)
    (f : Index → ℂ) (hf : supported f) (t : Index) (ht : t ∉ small) :
    r.excess f t ≤ 0 := by
  rcases t with ⟨a,b⟩
  simp only [small,mem_filter,box,mem_product,mem_range] at ht
  have hn : 15 ≤ a+b := by omega
  have h := if h : a+b < 1944 then hm a b hn h f hf else
    r.tail hr a b (le_of_not_gt h) (square f a b)
  unfold excess comp
  dsimp only
  rw [sum_congr rfl (r.charge_eq f a b hn),sum_sub_distrib]
  linarith only [h]

end Row

def FiniteBlocks := ∀ j : ℕ, j < 11 → (row j).Quartic ∧ (row j).Middle

end Strichartz.Free.Stability.Hermite
