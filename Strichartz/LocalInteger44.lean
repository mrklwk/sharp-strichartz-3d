module

public import Strichartz.LocalCertificate44
import all Strichartz.LocalCertificate44
public import Strichartz.ResolventExceptional33
import all Strichartz.ResolventExceptional33

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Integer checks for the local certificate. Reciprocal weights may be
rounded upwards; the rounding is justified before applying the small matrix. -/
noncomputable section
namespace Strichartz.Med.Local44
open Finset Free.Stability.Hermite
open Strichartz.Med.Resolvent32 Strichartz.Resolvent32 Strichartz.Local44

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]

theorem rounded_gram (p d cost : I → ℝ) (H : E → I → ℝ) (C : E → ℝ)
    (B S : ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i) (hB : 0 < B)
    (hc : ∀ i, B ≤ d i*cost i)
    (hg : ∀ z : E → ℝ,
      0 ≤ Strichartz.Resolvent32.form
        (Strichartz.Resolvent32.matrix (B*S^2) C p cost (fun i e => H e i)) z z) :
    ∀ z : E → ℝ, (∑ i, (p i/d i)*(∑ e, z e*H e i)^2) ≤
      S^2*∑ e, C e*(z e)^2 := by
  intro z
  have he := hg z
  rw [matrix_form] at he
  have hb : B*(∑ i, (p i/d i)*(∑ e, z e*H e i)^2) ≤
      energy p cost (fun i e => H e i) z := by
    rw [mul_sum]
    unfold energy eval
    apply sum_le_sum
    intro i _
    have hdiv : B / d i ≤ cost i := (div_le_iff₀ (hd i)).mpr (by
      simpa only [mul_comm] using hc i)
    have h := mul_le_mul_of_nonneg_right hdiv
      (mul_nonneg (hp i) (sq_nonneg (∑ e, z e*H e i)))
    have hw : (∑ e, H e i*z e) = ∑ e, z e*H e i := by
      apply sum_congr rfl
      intros; ring
    rw [hw]
    convert h using 1 <;> ring
  have hdC : Strichartz.Resolvent32.dot C z z = ∑ e, C e*(z e)^2 := by
    unfold Strichartz.Resolvent32.dot
    apply sum_congr rfl
    intros; ring
  rw [hdC] at he
  apply (mul_le_mul_iff_right₀ hB).mp
  nlinarith only [hb,he]

def integerOp (a b : ℕ) (v : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  (i:ℤ)*v (i-1) j + ((a-i:ℕ):ℤ)*v (i+1) j -
    ((j:ℤ)*v i (j-1) + ((b-j:ℕ):ℤ)*v i (j+1)) -
    ((a:ℤ)-b)*v i j

theorem integerOp_cast (a b : ℕ) (v : ℕ → ℕ → ℤ) (i j : ℕ) :
    (integerOp a b v i j:ℝ) = localOp a b (fun i j => (v i j:ℝ)) i j := by
  simp only [integerOp,localOp,neighbor,Int.cast_sub,Int.cast_add,
    Int.cast_mul,Int.cast_natCast]

theorem integer_certificate (a b M S B : ℕ)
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
    (hpos : Free.Gauss.RatTest.Positive (fun e k => (G e k:ℚ))) :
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
      have h := Strichartz.Med.Resolvent33.positive_form
        (fun e k => (G e k:ℚ)) hpos z
      simpa only [Rat.cast_intCast] using h

#print axioms rounded_gram
#print axioms integer_certificate
end Strichartz.Med.Local44
