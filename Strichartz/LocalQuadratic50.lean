module

public import Strichartz.LocalInteger44
import all Strichartz.LocalInteger44
public import Strichartz.DiagonalDominance50
import all Strichartz.DiagonalDominance50

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The local certificate needs only a nonnegative quadratic form. -/
noncomputable section
namespace Strichartz.Med.Local50
open Finset Free.Stability.Hermite
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44
variable {E : Type} [Fintype E] [DecidableEq E]

theorem integer_certificate_of_form (a b M S B : ℕ)
    (full : ℕ → ℕ → ℕ) (d extra cost : Points a b → ℕ)
    (group : Points a b → E) (rep : E → Points a b) (C : E → ℕ)
    (field : E → ℕ → ℕ → ℤ) (H : E → Points a b → ℤ) (G : E → E → ℤ)
    (hd : ∀ i, 0 < d i) (hS : 0 < S) (hB : 0 < B)
    (hsplit : ∀ i, d i+full i.1 i.2=M+extra i)
    (hC : ∀ e, C e=∑ i : Points a b,
      if group i=e then Resolvent32.p a b i*extra i else 0)
    (hgroup : ∀ i r, extra i ≠ 0 → f a b i r=f a b (rep (group i)) r)
    (hH : ∀ e i, H e i=(S:ℤ)*(if group i=e then (extra i:ℤ) else 0)-
      integerOp a b (field e) i.1 i.2)
    (hc : ∀ i, B ≤ d i*cost i)
    (hG : ∀ e k, G e k=(if e=k then ((B*S^2*C e:ℕ):ℤ) else 0)-
      ∑ i : Points a b, (Resolvent32.p a b i*cost i:ℕ)*H e i*H k i)
    (hpos : ∀ z : E → ℝ, 0 ≤ Strichartz.Resolvent32.form (fun e k => (G e k:ℝ)) z z) :
    Medium.Contra a b M (fun i => (full i.1 i.2:ℝ)) := by
  have hm : (fun e k => (G e k:ℝ)) =
      Strichartz.Resolvent32.matrix ((B:ℝ)*S^2) (fun e => (C e:ℝ))
        (fun i => (Resolvent32.p a b i:ℝ)) (fun i => (cost i:ℝ))
        (fun i e => (H e i:ℝ)) := by
    funext e k
    rw [hG]
    simp only [Strichartz.Resolvent32.matrix,Strichartz.Resolvent32.gram,
      Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_pow,
      Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      apply_ite,Int.cast_zero]
  apply certificate a b M S (fun i j => (full i j:ℝ))
    (fun i => (d i:ℝ)) (fun i => (extra i:ℝ)) group rep (fun e => (C e:ℝ))
    (fun e i j => (field e i j:ℝ)) (fun e i => (H e i:ℝ))
  · intro i; exact_mod_cast hd i
  · exact_mod_cast hS.ne'
  · intro i
    have h : (d i:ℝ)+full i.1 i.2=M+extra i := by exact_mod_cast hsplit i
    linarith only [h]
  · intro e; exact_mod_cast hC e
  · intro i r hi
    apply hgroup i r
    exact_mod_cast hi
  · intro e i
    rw [← integerOp_cast]
    exact_mod_cast hH e i
  · apply rounded_gram (fun i => (Resolvent32.p a b i:ℝ))
      (fun i => (d i:ℝ)) (fun i => (cost i:ℝ))
      (fun e i => (H e i:ℝ)) (fun e => (C e:ℝ)) B S
    · intro i; positivity
    · intro i; exact_mod_cast hd i
    · exact_mod_cast hB
    · intro i; exact_mod_cast hc i
    · intro z
      rw [← hm]
      exact hpos z


#print axioms integer_certificate_of_form
end Strichartz.Med.Local50
