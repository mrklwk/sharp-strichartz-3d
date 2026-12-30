module

public import Strichartz.HermiteTests
import all Strichartz.HermiteTests

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A formulation in which the test vectors themselves have finite
index sets. In the quartic test the outside mass is represented by an
additional nonnegative real variable. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset

abbrev Vector (a b : ℕ) := ↥(box a b) → ℂ

def lift (a b : ℕ) (v : Vector a b) (i : Index) :=
  if h : i ∈ box a b then if i=(0,0) ∨ 2 ≤ max i.1 i.2 then v ⟨i,h⟩ else 0 else 0

theorem lift_supported (a b : ℕ) (v : Vector a b) : supported (lift a b v) := by
  intro i hi h
  simp [lift,hi,not_le.mpr h]

variable {f g : Index → ℂ} {a b : ℕ}

theorem lift_eq (hf : supported f) (a b : ℕ) :
    Set.EqOn (lift a b (fun i => f i.val)) f (box a b) := by
  intro i hi
  have h : i ∈ box a b := hi
  rw [lift,dif_pos h]
  split
  · rfl
  · rename_i hh
    exact (hf i (fun e => hh (.inl e)) (lt_of_not_ge (fun e => hh (.inr e)))).symm

theorem other_mem (i : Index) : other a b i ∈ box a b := by
  simp only [other,box,mem_product,mem_range]; omega

theorem square_eq (h : Set.EqOn f g (box a b)) (i : Index) (hi : i ∈ box a b) :
    square f a b i = square g a b i := by
  rw [square,square,h hi,h (other_mem i)]

theorem proj_eq (h : Set.EqOn f g (box a b)) :
    projected a b (square f a b) = projected a b (square g a b) := by
  apply sum_congr rfl
  intro k _
  have hp := sum_congr (s₁:=box a b) rfl (fun i hi =>
    congrArg (fun x => (Z a b i k : ℂ)*x) (square_eq h i hi))
  rw [hp]

theorem excess_eq (r : Row) (h : Set.EqOn f g (box a b)) :
    r.excess f (a,b) = r.excess g (a,b) := by
  have h₀ : f (0,0) = g (0,0) := h (by simp [box])
  unfold Row.excess comp
  dsimp only
  rw [proj_eq h]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp only [Row.charge,Row.cross,Row.pair,ground,y,h₀,h hi,h (other_mem i)]
  · congr 1
    exact sum_congr rfl (fun i hi => by rw [square_eq h i hi])

namespace Row

def Tiny (r : Row) := ∀ v : Vector 14 14, ∀ t : ℝ, 0 ≤ t →
  let f := lift 14 14 v
  ∑ u ∈ small, r.excess f u ≤ r.corr f ((∑ i ∈ box 14 14, y f i)+t)

def Matrices (r : Row) := ∀ a b : ℕ, 15 ≤ a+b → a+b < 2*r.cutoff →
  ∀ v : Vector a b, let f := lift a b v
  projected a b (square f a b) ≤
    ∑ i ∈ box a b, r.diagWeight a b i * ‖square f a b i‖^2

theorem Tiny.quartic {r : Row} (hr : r.Tiny) : r.Quartic := by
  intro f hf s hs
  let v : Vector 14 14 := fun i => f i.val
  let g := lift 14 14 v
  have h : Set.EqOn g f (box 14 14) := lift_eq hf _ _
  have hy (i : Index) (hi : i ∈ box 14 14) : y g i = y f i := by rw [y,y,h hi]
  have hc : r.corr g s = r.corr f s := by
    have h₁ : r.adjustment g = r.adjustment f := by
      exact sum_congr rfl (fun i hi => by rw [hy i hi])
    rw [corr,corr,h₁]
  have he : (∑ u ∈ small, r.excess g u) = ∑ u ∈ small, r.excess f u := by
    apply sum_congr rfl
    rintro ⟨a,b⟩ hi
    apply excess_eq
    intro i hi'
    apply h
    simp only [small,mem_filter,mem_coe,box,mem_product,mem_range] at hi hi' ⊢
    omega
  have ht : (∑ u ∈ small, r.excess g u) ≤
      r.corr g ((∑ i ∈ box 14 14, y g i)+(s-∑ i ∈ box 14 14, y f i)) :=
    hr v _ (sub_nonneg.mpr hs)
  rw [sum_congr rfl hy,add_sub_cancel,he,hc] at ht
  exact ht

theorem Matrices.short {r : Row} (hr : r.Matrices) : r.Short := by
  intro a b hl hu f hf
  let g := lift a b (fun i => f i.val)
  have h : Set.EqOn g f (box a b) := lift_eq hf _ _
  rw [← proj_eq h]
  refine (hr a b hl hu (fun i => f i.val)).trans_eq ?_
  exact sum_congr rfl (fun i hi => by rw [← square_eq h i hi])

end Row

def FiniteInput := ∀ j : ℕ, j < 11 →
  (row j).Tiny ∧ (row j).Matrices ∧ (row j).Outer

theorem FiniteInput.tests (ht : FiniteInput) : Tests := by
  intro j hj
  obtain ⟨hq,hm,ho⟩ := ht j hj
  exact ⟨hq.quartic,hm.short,ho⟩

theorem table_of_finite_input (hf : Frames) (ht : FiniteInput) : Table :=
  table_of_tests hf ht.tests

end Strichartz.Free.Stability.Hermite
