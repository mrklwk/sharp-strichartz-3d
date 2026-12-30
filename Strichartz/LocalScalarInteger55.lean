module

public import Strichartz.LocalScalar55
import all Strichartz.LocalScalar55
public import Strichartz.LocalInteger44
import all Strichartz.LocalInteger44

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Integer hypotheses for the scalar certificate, with no unproved
identification of arrays or weights. -/
noncomputable section
namespace Strichartz.Med.Local55
open Finset Free.Stability.Hermite Strichartz.Med.Resolvent32
open Strichartz.Med.Local44 Strichartz.Free.Stability.ScalarBlock
variable {E : Type} [Fintype E]

def ipair (a b : ℕ) (A : Points a b → ℕ) (v w : Points a b → ℤ) : ℤ :=
  ∑ i, (A i:ℤ)*v i*w i

theorem ipair_cast (a b : ℕ) (A : Points a b → ℕ) (v w : Points a b → ℤ) :
    (ipair a b A v w:ℝ) = pair univ (fun i => (A i:ℝ))
      (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) := by
  simp only [ipair, pair, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

theorem integer_certificate (a b mass M B : ℕ)
    (full : ℕ → ℕ → ℕ) (d A χ₀ : Points a b → ℕ) (H : Points a b → ℤ)
    (χ : E → Points a b → ℕ) (G : E → Points a b → ℤ)
    (rep₀ : Points a b) (rep : E → Points a b)
    (field₀ : ℕ → ℕ → ℤ) (field : E → ℕ → ℕ → ℤ)
    (b₀ m₀ q₀ : ℕ) (β m q tr err : E → ℕ) (P : E → ℤ)
    (hM : 0 < M) (hB : 0 < B)
    (ha : ∀ i, 0 < A i)
    (hd : ∀ i, B*Resolvent32.p a b i ≤ A i*d i)
    (hb : ∀ e, 0 < β e) (hb₀ : 0 < b₀)
    (hq : ∀ e, q e*β e ≤ B*m e) (hq₀ : q₀*b₀ ≤ B*m₀)
    (hmass₀ : m₀ = ∑ i, Resolvent32.p a b i*χ₀ i)
    (hmass : ∀ e, m e = ∑ i, Resolvent32.p a b i*χ e i)
    (hfeature₀ : ∀ i r, χ₀ i ≠ 0 → f a b i r = f a b rep₀ r)
    (hfeature : ∀ e i r, χ e i ≠ 0 → f a b i r = f a b (rep e) r)
    (hsplit : ∀ i, d i+full i.1 i.2 = mass+q₀*χ₀ i+∑ e, q e*χ e i)
    (hH : ∀ i, H i = (M:ℤ)*χ₀ i+(∑ e, P e*χ e i)-integerOp a b field₀ i.1 i.2)
    (hG : ∀ e i, G e i = (M:ℤ)*χ e i-integerOp a b (field e) i.1 i.2)
    (ht : ∀ e, (B:ℤ)*ipair a b A (G e) (G e) ≤ (tr e:ℤ)*((M:ℤ)^2*β e))
    (he : ∀ e, 8*(ipair a b A (G e) H-(M:ℤ)*β e*P e)^2 ≤ (err e:ℤ)*((M:ℤ)^2*β e))
    (trace : 8*(∑ e, tr e) ≤ 7*B)
    (cost : ipair a b A H H+(∑ e, (err e:ℤ)) ≤ (M:ℤ)^2*b₀+∑ e, (β e:ℤ)*P e^2) :
    Medium.Contra a b mass (fun i => (full i.1 i.2:ℝ)) := by
  apply certificate a b mass M B (fun i j => (full i j:ℝ))
    (fun i => (d i:ℝ)) (fun i => (A i:ℝ)) (fun i => (H i:ℝ)) (fun i => (χ₀ i:ℝ))
    (fun e i => (χ e i:ℝ)) (fun e i => (G e i:ℝ)) rep₀ rep
    (fun i j => (field₀ i j:ℝ)) (fun e i j => (field e i j:ℝ))
    b₀ m₀ q₀ (fun e => (β e:ℝ)) (fun e => (m e:ℝ)) (fun e => (q e:ℝ))
    (fun e => (P e:ℝ)) (fun e => (tr e:ℝ)) (fun e => (err e:ℝ))
  · exact_mod_cast hM
  · exact_mod_cast hB
  · intro i; exact_mod_cast ha i
  · intro i; exact_mod_cast hd i
  · intro e; exact_mod_cast hb e
  · exact_mod_cast hb₀
  · intro e; exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · intro e; exact_mod_cast hq e
  · exact_mod_cast hq₀
  · exact_mod_cast hmass₀
  · intro e; exact_mod_cast hmass e
  · intro i r hi; apply hfeature₀ i r; exact_mod_cast hi
  · intro e i r hi; apply hfeature e i r; exact_mod_cast hi
  · intro i; exact_mod_cast hsplit i
  · intro i
    rw [← integerOp_cast]
    exact_mod_cast hH i
  · intro e i
    rw [← integerOp_cast]
    exact_mod_cast hG e i
  · intro e
    rw [← ipair_cast]
    exact_mod_cast ht e
  · intro e
    rw [← ipair_cast]
    exact_mod_cast he e
  · exact_mod_cast trace
  · rw [← ipair_cast]
    exact_mod_cast cost

#print axioms integer_certificate
end Strichartz.Med.Local55
