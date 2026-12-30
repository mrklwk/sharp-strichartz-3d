module

public import Strichartz.LocalKraw44
import all Strichartz.LocalKraw44

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A local residual certificate implies the precise planar block inequality
already used by the sharp three-dimensional theorem. -/
noncomputable section
namespace Strichartz.Med.Local44
open Finset Free.Stability.Hermite
open Strichartz.Med.Resolvent32 Strichartz.Resolvent32 Strichartz.Local44

def extension (a b : ℕ) (x : Col a b → ℝ) (i j : ℕ) : ℝ :=
  ∑ r : Col a b, x r * (K a i r * K b j r)

theorem extension_eq (a b : ℕ) (x : Col a b → ℝ) (i : Points a b) :
    extension a b x i.1 i.2 = eval (fun i r => (f a b i r:ℝ)) x i := by
  simp only [extension,eval,f_cast]
  apply sum_congr rfl
  intros; ring

theorem sum_pairing (a b : ℕ) (u v : ℕ → ℕ → ℝ) :
    (∑ i : Points a b, (Resolvent32.p a b i:ℝ)*u i.1 i.2*v i.1 i.2) =
      pairing a b u v := by
  simp only [Resolvent32.p,Nat.cast_mul,Fintype.sum_prod_type,Strichartz.Local44.pairing]
  have hj (i : Fin (a+1)) :
      (∑ j : Fin (b+1), (a.choose i:ℝ)*(b.choose j:ℝ)*u i j*v i j) =
        ∑ j ∈ range (b+1), (a.choose i:ℝ)*(b.choose j:ℝ)*u i j*v i j :=
    Fin.sum_univ_eq_sum_range
      (fun j : ℕ => (a.choose i.val:ℝ)*(b.choose j:ℝ)*u i.val j*v i.val j) (b+1)
  simp_rw [hj]
  exact Fin.sum_univ_eq_sum_range
    (fun i : ℕ => ∑ j ∈ range (b+1), (a.choose i:ℝ)*(b.choose j:ℝ)*u i j*v i j) (a+1)

theorem residual_pairing (a b : ℕ) (x : Col a b → ℝ) (v : ℕ → ℕ → ℝ) :
    (∑ i : Points a b, (Resolvent32.p a b i:ℝ)*
      localOp a b v i.1 i.2*eval (fun i r => (f a b i r:ℝ)) x i) = 0 := by
  have he : (∑ i : Points a b, (Resolvent32.p a b i:ℝ)*
      localOp a b v i.1 i.2*eval (fun i r => (f a b i r:ℝ)) x i) =
      pairing a b (extension a b x) (localOp a b v) := by
    rw [← sum_pairing]
    apply sum_congr rfl
    intro i _
    rw [extension_eq]
    ring
  rw [he]
  exact local_orthogonal a b (fun r : Col a b => r.val) x v

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem certificate (a b : ℕ) (M S : ℝ)
    (full : ℕ → ℕ → ℝ) (d extra : Points a b → ℝ)
    (group : Points a b → E) (rep : E → Points a b)
    (C : E → ℝ) (field : E → ℕ → ℕ → ℝ) (H : E → Points a b → ℝ)
    (hd : ∀ i, 0 < d i) (hS : S ≠ 0)
    (hsplit : ∀ i, d i = M-full i.1 i.2+extra i)
    (hC : ∀ e, C e = ∑ i : Points a b,
      if group i=e then (Resolvent32.p a b i:ℝ)*extra i else 0)
    (hgroup : ∀ i r, extra i ≠ 0 → f a b i r = f a b (rep (group i)) r)
    (hH : ∀ e i, H e i =
      S*(if group i=e then extra i else 0)-localOp a b (field e) i.1 i.2)
    (hgram : ∀ z : E → ℝ,
      (∑ i, ((Resolvent32.p a b i:ℝ)/d i)*(∑ e, z e*H e i)^2) ≤
        S^2*∑ e, C e*(z e)^2) :
    Medium.Contra a b M (fun i => full i.1 i.2) := by
  apply contra a b M (fun i => full i.1 i.2)
  intro x
  let u : Points a b → ℝ := eval (fun i r => (f a b i r:ℝ)) x
  let v : E → ℝ := fun e => u (rep e)
  have hu (i : Points a b) (hi : extra i ≠ 0) : u i = v (group i) := by
    dsimp [u,v,eval]
    apply sum_congr rfl
    intro r _
    rw [hgroup i r hi]
  have hm (i : Points a b) : extra i*u i = extra i*v (group i) := by
    by_cases hi : extra i=0
    · simp only [hi,zero_mul]
    · rw [hu i hi]
  have hp (e : E) : (∑ i : Points a b, (Resolvent32.p a b i:ℝ)*H e i*u i) =
      S*C e*v e := by
    have ha : (∑ i : Points a b, (Resolvent32.p a b i:ℝ)*
        (if group i=e then extra i else 0)*u i) = C e*v e := by
      rw [hC,sum_mul]
      apply sum_congr rfl
      intro i _
      by_cases hi : group i=e
      · simp only [hi,if_true]
        rw [mul_assoc,hm,hi]
        ring
      · simp only [if_neg hi,mul_zero,zero_mul]
    calc
      _ = S*(∑ i : Points a b, (Resolvent32.p a b i:ℝ)*
          (if group i=e then extra i else 0)*u i) -
          ∑ i : Points a b, (Resolvent32.p a b i:ℝ)*
            localOp a b (field e) i.1 i.2*u i := by
        rw [mul_sum,← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [hH]
        ring
      _ = _ := by rw [ha,residual_pairing]; ring
  have hs : (∑ i : Points a b, (Resolvent32.p a b i:ℝ)*
        (d i-(M-full i.1 i.2))*(u i)^2) = ∑ e, C e*(v e)^2 := by
    have he (i : Points a b) : extra i*(u i)^2=extra i*(v (group i))^2 := by
      by_cases hi : extra i=0
      · simp only [hi,zero_mul]
      · rw [hu i hi]
    simp only [hC,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,if_true]
    apply sum_congr rfl
    intro i _
    rw [hsplit,add_sub_cancel_left,mul_assoc,he]
    ring
  have h := local_form (fun i => (Resolvent32.p a b i:ℝ))
    (fun i => M-full i.1 i.2) d H C S
    (fun _ => Nat.cast_nonneg _) hd hS hgram u v hp hs
  have he : (∑ i : Points a b, (Resolvent32.p a b i:ℝ)*
        (M-full i.1 i.2)*(u i)^2) =
      M*energy (fun i => (Resolvent32.p a b i:ℝ)) (fun _ => 1)
        (fun i r => (f a b i r:ℝ)) x -
      energy (fun i => (Resolvent32.p a b i:ℝ)) (fun i => full i.1 i.2)
        (fun i r => (f a b i r:ℝ)) x := by
    simp only [energy,mul_one,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [u]
    ring
  rw [he,frame] at h
  linarith only [h]

#print axioms residual_pairing
#print axioms certificate
end Strichartz.Med.Local44
