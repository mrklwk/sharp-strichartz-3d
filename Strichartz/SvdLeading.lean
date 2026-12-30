module

public import Strichartz.Svd
import all Strichartz.Svd

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Separating a largest Schmidt coefficient

A summable family of squares has only finitely many terms above a
positive threshold. Compare to any one positive term, then maximize
over the finite set. The reindexing allows the remainder to be empty.
-/
noncomputable section
open Filter
namespace Strichartz.Svd

variable {ι κ : Type}

theorem largest {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hs : HasSum (fun i => a i ^ 2) 1) : ∃ j, ∀ i, a i ≤ a j := by
  classical
  have hi : Nonempty ι := by
    by_contra! h
    exact one_ne_zero (hs.unique hasSum_empty)
  obtain ⟨k⟩ := hi
  have hf : {i | ¬a i ^ 2 < a k ^ 2}.Finite :=
    eventually_cofinite.mp (hs.summable.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (pow_pos (ha k) 2)))
  have hk : k ∈ hf.toFinset := hf.mem_toFinset.mpr (lt_irrefl _)
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image hf.toFinset a ⟨k,hk⟩
  refine ⟨j,fun i => ?_⟩
  by_cases hi : a i ^ 2 < a k ^ 2
  · exact (le_of_sq_le_sq hi.le (ha k).le).trans (hm k hk)
  · exact hm i (hf.mem_toFinset.mpr hi)

theorem leading [Countable ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hs : HasSum (fun i => a i ^ 2) 1) :
    ∃ (κ : Type) (_ : Countable κ) (σ : (Unit ⊕ κ) ≃ ι),
      ∀ i, a (σ i) ≤ a (σ (.inl ())) := by
  classical
  obtain ⟨j,hj⟩ := largest ha hs
  let κ := {i : ι // i ≠ j}
  let p : Unit ≃ {i : ι // i = j} := (Equiv.Set.singleton j).symm
  let σ : Unit ⊕ κ ≃ ι := (Equiv.sumCongr p (Equiv.refl κ)).trans (Equiv.sumCompl (· = j))
  have he : σ (.inl ()) = j := (p ()).property
  exact ⟨κ,inferInstance,σ,fun i => by rw [he]; exact hj _⟩

theorem split_sum {A : Type*} [NormedAddCommGroup A] {x : A} {g : ι → A}
    (σ : (Unit ⊕ κ) ≃ ι) (h : HasSum g x) :
    HasSum (fun i => g (σ (.inr i))) (x - g (σ (.inl ()))) := by
  classical
  let t := (Sum.inl () : Unit ⊕ κ)
  let r := fun i => g (σ i) - if i = t then g (σ t) else 0
  have hr : HasSum r (x - g (σ t)) := (σ.hasSum_iff.mpr h).sub (hasSum_ite_eq t _)
  have hh : ∀ j ∉ Set.range (Sum.inr : κ → Unit ⊕ κ), r j = 0 := by
    rintro (⟨⟩|j) hj
    · simp [r,t]
    · exact (hj ⟨j,rfl⟩).elim
  simpa [Function.comp_def,r,t] using (Sum.inr_injective.hasSum_iff hh).mpr hr

theorem leading_series {A B H : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup H]
    [Countable ι] {e : ι → A} {v : ι → B} {a : ι → ℝ}
    {P : A → B → ℝ → H} {x : H} (he : Orthonormal ℂ e) (hv : Orthonormal ℂ v)
    (ha : ∀ i, 0 < a i) (hs : HasSum (fun i => a i ^ 2) 1)
    (het : HasSum (fun i => P (e i) (v i) (a i)) x) :
    ∃ (κ : Type) (_ : Countable κ) (E : Unit ⊕ κ → A) (V : Unit ⊕ κ → B)
      (b : Unit ⊕ κ → ℝ), Orthonormal ℂ E ∧ Orthonormal ℂ V ∧
      (∀ i, 0 < b i) ∧ (∀ i, b i ≤ b (.inl ())) ∧
      HasSum (fun i => b i ^ 2) 1 ∧ HasSum (fun i => P (E i) (V i) (b i)) x := by
  obtain ⟨κ,hκ,σ,hl⟩ := leading ha hs
  exact ⟨κ,hκ,e ∘ σ,v ∘ σ,a ∘ σ,he.comp σ σ.injective,hv.comp σ σ.injective,
    fun i => ha _,hl,σ.hasSum_iff.mpr hs,σ.hasSum_iff.mpr het⟩

end Strichartz.Svd
