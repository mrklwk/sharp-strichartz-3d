module

public import Mathlib.Analysis.InnerProductSpace.Dual
import all Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import all Mathlib.Analysis.Normed.Operator.Compact.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Kernels as norm limits of finite-rank operators

Use the Riesz theorem in the second factor. Simple tensors give rank-one
operators and the operator norm is at most the norm of the kernel.
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open InnerProductSpace
namespace Strichartz.KernelOp
variable {A B H : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
   [NormedAddCommGroup B] [InnerProductSpace ℂ B]
   [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The elementary tensors use the conjugate of the first argument. -/
structure System (K : A → B → H) : Prop where
  pair : ∀ u x v y, ⟪K u v,K x y⟫_ℂ = ⟪x,u⟫_ℂ * ⟪v,y⟫_ℂ
  norm : ∀ u v, ‖K u v‖ = ‖u‖ * ‖v‖
  total : (Submodule.span ℂ (Set.range (fun p : A × B => K p.1 p.2))).topologicalClosure = ⊤

namespace System
variable {K : A → B → H}

theorem total_elim (h : System K) (P : H → Prop) (hp : IsClosed {f | P f})
    (hk : ∀ u v, P (K u v)) (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (a : ℂ) x, P x → P (a • x)) (f : H) : P f := by
  let S := Submodule.span ℂ (Set.range (fun p : A × B => K p.1 p.2))
  have hf : f ∈ S.topologicalClosure := by rw [show S.topologicalClosure = ⊤ from h.total]; trivial
  refine closure_minimal (s := (S : Set H)) (t := {x | P x}) ?_ hp hf
  intro u hu
  change P u
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨p,rfl⟩ := hx; exact hk _ _
  | zero => exact hz
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul a x _ hx => exact hs a x hx

theorem ext (h : System K) {x y : H}
    (p : ∀ u v, ⟪K u v,x⟫_ℂ = ⟪K u v,y⟫_ℂ) : x = y := by
  apply ext_inner_left ℂ
  exact h.total_elim (fun z => ⟪z,x⟫_ℂ = ⟪z,y⟫_ℂ)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    p (by simp) (by intro a b ha hb; rw [inner_add_left,inner_add_left,ha,hb])
    (by intro c a ha; rw [inner_smul_left,inner_smul_left,ha])

theorem add_left (h : System K) (x y : A) (v : B) : K (x+y) v = K x v + K y v := by
  apply h.ext
  intro u w
  rw [inner_add_right,h.pair,h.pair,h.pair,inner_add_left,add_mul]

theorem smul_left (h : System K) (c : ℂ) (x : A) (v : B) : K (c • x) v = conj c • K x v := by
  apply h.ext
  intro u w
  rw [inner_smul_right,h.pair,h.pair,inner_smul_left,mul_assoc]

def rightMap (h : System K) (x : A) : B →ₗ[ℂ] H where
  toFun := K x
  map_add' v w := by
    apply h.ext
    intro u z
    rw [inner_add_right,h.pair,h.pair,h.pair,inner_add_right,mul_add]
  map_smul' c v := by
    apply h.ext
    intro u z
    rw [inner_smul_right,h.pair,h.pair,inner_smul_right,RingHom.id_apply,mul_left_comm]

def right (h : System K) (x : A) : B →L[ℂ] H :=
  (h.rightMap x).mkContinuous ‖x‖ (fun y => (h.norm x y).le)

theorem right_le (h : System K) (x : A) : ‖h.right x‖ ≤ ‖x‖ :=
  (h.rightMap x).mkContinuous_norm_le (norm_nonneg _) (fun y => (h.norm x y).le)

variable [CompleteSpace B]

def value (h : System K) (f : H) (x : A) : B :=
  (toDual ℂ B).symm ((innerSL ℂ f).comp (h.right x))

theorem value_eq (h : System K) (f : H) (x : A) (y : B) :
    ⟪h.value f x,y⟫_ℂ = ⟪f,K x y⟫_ℂ := by
  rw [value,toDual_symm_apply]
  rfl

theorem value_le (h : System K) (f : H) (x : A) :
    ‖h.value f x‖ ≤ ‖f‖*‖x‖ := by
  rw [value,LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm]
  exact mul_le_mul_of_nonneg_left (h.right_le _) (norm_nonneg _)

def operator₀ (h : System K) (f : H) : A →ₗ[ℂ] B where
  toFun := h.value f
  map_add' x y := by
    apply ext_inner_right ℂ
    intro z
    rw [inner_add_left,h.value_eq,h.value_eq,h.value_eq,h.add_left,inner_add_right]
  map_smul' c x := by
    apply ext_inner_right ℂ
    intro z
    rw [inner_smul_left,h.value_eq,h.value_eq,h.smul_left,inner_smul_right,RingHom.id_apply]

def operator (h : System K) (f : H) : A →L[ℂ] B :=
  (h.operator₀ f).mkContinuous ‖f‖ (h.value_le f)

theorem operator_eq (h : System K) (f : H) (x : A) (y : B) :
    ⟪h.operator f x,y⟫_ℂ = ⟪f,K x y⟫_ℂ := h.value_eq f x y

theorem operator_le (h : System K) (f : H) : ‖h.operator f‖ ≤ ‖f‖ :=
  (h.operator₀ f).mkContinuous_norm_le (norm_nonneg _) (h.value_le f)

end System
end Strichartz.KernelOp
