module

public import Strichartz.Finite31IntegerGram
import all Strichartz.Finite31IntegerGram
public import Strichartz.Finite31TriangularTrace
import all Strichartz.Finite31TriangularTrace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A middle-degree matrix is identified using separately checked entries
of its coefficient and column tables, so each coefficient is computed once. -/
namespace Strichartz.Med.Finite31
open Free.Stability.Hermite

theorem total_congr31 (n : ℕ) {f g : ℕ → ℤ}
    (h : ∀ i < n, f i = g i) : Medium.total n f = Medium.total n g := by
  simp only [Medium.total_eq]
  exact Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

def entriesGram31 (a b : ℕ) (d : Medium.Col a b → ℤ)
    (c : ℕ → ℕ → ℤ) (v : Medium.Col a b → ℕ → ℕ → ℤ)
    (r t : Medium.Col a b) : ℤ :=
  (if r=t then d r else 0) -
    Medium.total (a+1) fun i => Medium.total (b+1) fun j => c i j * v r i j * v t i j

theorem entriesGram31_eq (a b : ℕ) (ca cb : List ℕ) (wa wb : List ℤ)
    (w : ℕ → ℕ → ℕ) (d : Medium.Col a b → ℤ)
    (c : ℕ → ℕ → ℤ) (v : Medium.Col a b → ℕ → ℕ → ℤ)
    (hd : ∀ r, d r = (mass * 2^(a+b) * tableChoose a ca r * tableChoose b cb r : ℕ))
    (hc : ∀ i : Fin (a+1), ∀ j : Fin (b+1),
      c i j = (w i j * tableChoose a ca i * tableChoose b cb j : ℕ))
    (hv : ∀ r, ∀ i : Fin (a+1), ∀ j : Fin (b+1),
      v r i j = tableK a wa i r * tableK b wb j r) :
    entriesGram31 a b d c v = integerGram31 a b ca cb wa wb w := by
  funext r t
  simp only [entriesGram31,integerGram31,hd]
  congr 1
  apply total_congr31
  intro i hi
  apply total_congr31
  intro j hj
  have hc' := hc ⟨i,hi⟩ ⟨j,hj⟩
  have hr := hv r ⟨i,hi⟩ ⟨j,hj⟩
  have ht := hv t ⟨i,hi⟩ ⟨j,hj⟩
  simpa only [hc',hr,ht]

#print axioms entriesGram31_eq
end Strichartz.Med.Finite31
