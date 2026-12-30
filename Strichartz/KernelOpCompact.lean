module

public import Strichartz.KernelOpAbstract
import all Strichartz.KernelOpAbstract

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Compactness of the operator defined by a square integrable kernel -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open InnerProductSpace
namespace Strichartz.KernelOp.System
variable {A B H : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
   [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
   [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : A → B → H}

def linear (h : System K) : H →ₗ[ℂ] (A →L[ℂ] B) where
  toFun := h.operator
  map_add' f g := by
    apply ContinuousLinearMap.ext
    intro a
    apply ext_inner_right ℂ
    intro b
    change ⟪h.operator (f + g) a,b⟫_ℂ = ⟪h.operator f a + h.operator g a,b⟫_ℂ
    rw [inner_add_left,h.operator_eq,h.operator_eq,h.operator_eq,
      inner_add_left]
  map_smul' c f := by
    apply ContinuousLinearMap.ext
    intro a
    apply ext_inner_right ℂ
    intro b
    change ⟪h.operator (c • f) a,b⟫_ℂ = ⟪c • h.operator f a,b⟫_ℂ
    rw [inner_smul_left,h.operator_eq,h.operator_eq,
      inner_smul_left]

def transform (h : System K) : H →L[ℂ] (A →L[ℂ] B) :=
  h.linear.mkContinuous 1 (fun f => by rw [one_mul]; exact h.operator_le f)

theorem pairing (h : System K) (f : H) (u : A) (v : B) :
    ⟪h.transform f u,v⟫_ℂ = ⟪f,K u v⟫_ℂ := h.operator_eq f u v

theorem norm_le (h : System K) (f : H) : ‖h.transform f‖ ≤ ‖f‖ := h.operator_le f

theorem tensor_apply (h : System K) (u : A) (v : B) (x : A) :
    h.transform (K u v) x = ⟪u,x⟫_ℂ • v := by
  apply ext_inner_right ℂ
  intro y
  rw [h.pairing,h.pair,inner_smul_left,inner_conj_symm]

theorem compact_tensor (h : System K) (u : A) (v : B) :
    IsCompactOperator (h.transform (K u v)) := by
  have he : ⇑(h.transform (K u v)) = (fun z : ℂ => z • v) ∘ innerSL ℂ u := by
    funext x
    exact h.tensor_apply u v x
  rw [he]
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ u)).continuous_comp
    (continuous_id.smul continuous_const)

theorem compact (h : System K) (f : H) : IsCompactOperator (h.transform f) := by
  refine h.total_elim (fun g => IsCompactOperator (h.transform g))
    (isClosed_setOf_isCompactOperator.preimage h.transform.continuous) h.compact_tensor ?_ ?_ ?_ f
  · simp only [map_zero]
    exact isCompactOperator_zero
  · intro g k hg hk
    rw [map_add]
    exact hg.add hk
  · intro c g hg
    rw [map_smul]
    exact hg.smul c

end Strichartz.KernelOp.System
