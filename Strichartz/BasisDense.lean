module

public import Strichartz.BasisPair
import all Strichartz.BasisPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Approximation by finite oscillator expansions

Totality follows from the Parseval identity even for a family containing
vacant modes. For the line approximation we discard the initial segment
where the approximants may vanish, then normalize the whole remaining tail.
-/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss.Signed
open ProductL2 Projection.Schur

def finiteSpan {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type} (e : ι → E) := Submodule.span ℂ (Set.range e)

theorem finiteSpan_dense {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {ι : Type} {e : ι → E} (he : Tight e) :
    Dense (finiteSpan e : Set E) := by
  have hc : (finiteSpan e).topologicalClosure = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply he.ext_zero
    intro i
    rw [inner_eq_zero_symm]
    exact (Submodule.mem_orthogonal _ _).mp hx _ (subset_closure (Submodule.subset_span ⟨i,rfl⟩))
  intro x
  change x ∈ (finiteSpan e).topologicalClosure
  rw [hc]
  exact Submodule.mem_top

theorem approx_line {v : LineH} (hv : ‖v‖ = 1) {h : ℕ → LineH} (hh : Tight h) :
    ∃ w : ℕ → LineH, (∀ n, w n ∈ finiteSpan h ∧ ‖w n‖ = 1) ∧ Tendsto w atTop (𝓝 v) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (finiteSpan_dense hh v)
  have hn := ht.norm
  rw [hv] at hn
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hn.eventually_ne one_ne_zero)
  refine ⟨fun n => (↑‖u (n+k)‖ : ℂ)⁻¹ • u (n+k),fun n => ⟨(finiteSpan h).smul_mem _
    (hu (n+k)),?_⟩,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (hk (n+k) (Nat.le_add_left _ _))]
  · simpa only [Function.comp_def,Complex.ofReal_one,inv_one,one_smul] using
      ((hn.ofReal.inv₀ (by simp)).smul ht).comp (tendsto_add_atTop_nat k)

theorem approx_full {e : Mode → PlaneH} {h : ℕ → LineH} (he : Tight e) (hh : Tight h)
    (G : H) : ∃ W : ℕ → H, (∀ n, W n ∈ finiteSpan
      (fun k : Mode × ℕ => separatedInput (e k.1) (h k.2))) ∧ Tendsto W atTop (𝓝 G) :=
  mem_closure_iff_seq_limit.mp (finiteSpan_dense ((he.tensor_product hh).isometry joinL2) G)

end Strichartz.Free.Gauss.Signed
