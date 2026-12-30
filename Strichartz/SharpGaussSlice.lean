module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import all Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
import all Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.LinearMap
import all Mathlib.LinearAlgebra.Dimension.LinearMap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Approximating a vector while preserving finitely many moments

A right inverse on the range of the restricted moment map is continuous
because that range is finite dimensional. It corrects each approximant
by a vector of the dense submodule tending to zero.
-/
noncomputable section
open Filter
open scoped Topology
namespace Strichartz.Free.Gauss

theorem dense_slice {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (S : Submodule ℂ H) (hS : Dense (S : Set H)) (A : H →L[ℂ] F) (y : H) :
    ∃ v : ℕ → H, Tendsto v atTop (𝓝 y) ∧ ∀ n, v n ∈ S ∧ A (v n) = A y := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hS y)
  let f : S →ₗ[ℂ] F := A.toLinearMap.comp S.subtype
  let R := LinearMap.range f
  have ha : Tendsto (fun n => A (u n)) atTop (𝓝 (A y)) := (A.continuous.tendsto _).comp ht
  have hy : A y ∈ R :=
    R.closed_of_finiteDimensional.mem_of_tendsto ha
      (Eventually.of_forall fun n => ⟨⟨u n,hu n⟩,rfl⟩)
  let r : R := ⟨A y,hy⟩
  let a (n : ℕ) : R := f.rangeRestrict ⟨u n,hu n⟩
  have ht' : Tendsto a atTop (𝓝 r) := tendsto_subtype_rng.mpr ha
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let B : R →ₗ[ℂ] H := S.subtype.comp g
  have hB (x : R) : A (B x) = (x : F) := by
    exact congrArg (fun z : R => (z : F)) (LinearMap.congr_fun hg x)
  have hd : Tendsto (fun n => B (r-a n)) atTop (𝓝 (B (r-r))) :=
    (B.continuous_of_finiteDimensional.tendsto _).comp (tendsto_const_nhds.sub ht')
  refine ⟨fun n => u n + B (r-a n),?_,fun n => ⟨S.add_mem (hu n) (g (r-a n)).property,?_⟩⟩
  · simpa only [sub_self,map_zero,add_zero] using ht.add hd
  · rw [map_add,hB]
    change A (u n) + (A y - A (u n)) = A y
    exact add_sub_cancel _ _

end Strichartz.Free.Gauss
