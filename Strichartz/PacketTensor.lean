module

public import Strichartz.FreeGroup
import all Strichartz.FreeGroup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Polynomial kernels for the quadratic Gaussian test
We keep the coordinate arrays of x^{⊗d} and its variation together.
No infinite-dimensional tensor product is needed.
-/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Tensor

def pos (K : R3 → R3 → ℝ) : Prop :=
  ∀ (S : Finset R3) (a : R3 → ℝ), 0 ≤ ∑ x ∈ S, ∑ y ∈ S, a x * a y * K x y

theorem gram {ι : Type} [Fintype ι] (F : R3 → ι → ℝ) :
    pos (fun x y => ∑ i, F x i * F y i) := by
  intro S a
  have he : (∑ x ∈ S, ∑ y ∈ S, a x * a y * ∑ i, F x i * F y i) =
      ∑ i, (∑ x ∈ S, a x * F x i)^2 := by
    simp only [pow_two,Finset.mul_sum,Finset.sum_mul]
    conv_rhs =>
      rw [sum_comm]
      arg 2
      ext x
      rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  exact sum_nonneg fun _ _ => sq_nonneg _

def xyz (x : R3) : Fin 3 → ℝ := ![x.ofLp.1.ofLp.1,x.ofLp.1.ofLp.2,x.ofLp.2]

theorem dot (x y : R3) : ∑ i, xyz x i * xyz y i = ⟪x,y⟫_ℝ := by
  have h (u v : ℝ) : ⟪u,v⟫_ℝ = v*u := rfl
  simp [xyz,Fin.sum_univ_succ,WithLp.prod_inner_apply,h]
  ring

def d1 (n : ℕ) (p : ℝ) := (n:ℝ) * p^(n-1)
def d2 (n : ℕ) (p : ℝ) := (n:ℝ) * ((n:ℝ)-1) * p^(n-2)

theorem d1_succ (n : ℕ) (p : ℝ) : d1 (n+1) p = d1 n p*p + p^n := by
  cases n <;> simp only [d1,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
    Nat.add_sub_cancel,Nat.zero_sub,pow_zero,pow_succ] <;> ring

theorem d2_succ (n : ℕ) (p : ℝ) : d2 (n+1) p = d2 n p*p + 2*d1 n p := by
  match n with
  | 0 | 1 => norm_num [d1,d2]
  | n+2 =>
    unfold d1 d2
    rw [show n+2+1-2 = n+1 by omega,show n+2-1=n+1 by omega,Nat.add_sub_cancel,pow_succ]
    push_cast
    ring

theorem feature (V : R3 → R3) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (F D : R3 → ι → ℝ), ∀ x y : R3,
      (∑ i, F x i * F y i) = ⟪x,y⟫_ℝ^n ∧
      (∑ i, D x i * F y i) = d1 n ⟪x,y⟫_ℝ * ⟪V x,y⟫_ℝ ∧
      (∑ i, D x i * D y i) = d1 n ⟪x,y⟫_ℝ * ⟪V x,V y⟫_ℝ +
         d2 n ⟪x,y⟫_ℝ * ⟪V x,y⟫_ℝ * ⟪x,V y⟫_ℝ := by
  induction n with
  | zero => exact ⟨Unit,inferInstance,fun _ _ => 1,fun _ _ => 0,by simp [d1,d2]⟩
  | succ n ih =>
    obtain ⟨ι,hi,F,D,h⟩ := ih
    refine ⟨ι × Fin 3,inferInstance,fun x i => F x i.1 * xyz x i.2,
      fun x i => D x i.1 * xyz x i.2 + F x i.1 * xyz (V x) i.2,?_⟩
    intro x y
    have hprod (U W : R3 → ι → ℝ) (u w : R3) :
        (∑ i : ι × Fin 3, U x i.1 * xyz u i.2 * (W y i.1 * xyz w i.2)) =
          (∑ i, U x i * W y i) * ⟪u,w⟫_ℝ := by
      rw [Fintype.sum_prod_type,← dot,sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have he : (∑ i, F x i * D y i) = d1 n ⟪x,y⟫_ℝ * ⟪x,V y⟫_ℝ := by
      rw [real_inner_comm y x,real_inner_comm (V y) x,← (h y x).2.1]
      exact sum_congr rfl fun i _ => mul_comm _ _
    simp only [add_mul,mul_add,sum_add_distrib,hprod,(h x y).1,(h x y).2.1,(h x y).2.2,
      he,d1_succ,d2_succ,pow_succ]
    refine ⟨trivial,?_,?_⟩ <;> ring

theorem powers_pos (n : ℕ) : pos (fun x y => ⟪x,y⟫_ℝ^n) := by
  obtain ⟨ι,hi,F,D,h⟩ := feature id n
  have he : (fun x y => ⟪x,y⟫_ℝ^n) = (fun x y => ∑ i, F x i * F y i) :=
    funext fun x => funext fun y => (h x y).1.symm
  rw [he]
  exact gram F

def variation (V : R3 → R3) (n : ℕ) (x y : R3) :=
  d1 n ⟪x,y⟫_ℝ * ⟪V x,V y⟫_ℝ + d2 n ⟪x,y⟫_ℝ * ⟪V x,y⟫_ℝ * ⟪x,V y⟫_ℝ

theorem deriv_pos (V : R3 → R3) (n : ℕ) : pos (variation V n) := by
  obtain ⟨ι,hi,F,D,h⟩ := feature V n
  have he : variation V n = (fun x y => ∑ i, D x i * D y i) :=
    funext fun x => funext fun y => (h x y).2.2.symm
  rw [he]
  exact gram D

theorem pos.add {K L : R3 → R3 → ℝ} (h : pos K) (g : pos L) :
    pos (fun x y => K x y + L x y) := by
  intro S a
  simp only [mul_add,sum_add_distrib]
  exact add_nonneg (h S a) (g S a)

theorem pos.scale {K : R3 → R3 → ℝ} (h : pos K) {b : ℝ} (hb : 0 ≤ b) :
    pos (fun x y => b*K x y) := by
  intro S a
  simp only [mul_left_comm (a _ * a _) b,← mul_sum]
  exact mul_nonneg hb (h S a)

theorem rankone (f : R3 → ℝ) : pos (fun x y => f x * f y) := by
  simpa using gram (fun x (_ : Unit) => f x)

end Strichartz.Free.Gauss.Tensor
