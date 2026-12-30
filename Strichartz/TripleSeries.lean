module

public import Strichartz.TripleSeriesODE
import all Strichartz.TripleSeriesODE

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Recurrence for ordinary coefficients of a line packet with quadratic
exponential generating function. The inner product is conjugate-linear
in the first argument, which conjugates both recurrence parameters. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.TripleBlock
open Strichartz.Free Gauss.Line.Fock

theorem line_recurrence_explicit {a : ℂ} (ha : 0 < a.re) (c : ℂ) (p : LineH) (C A B : ℂ)
    (he : ∀ z : ℂ, ⟪p,Basis.shift ha c z⟫_ℂ = C * Complex.exp (A*z+B*z^2)) :
    let f := lineCoeff (Basis.shifted ha c) p
    ∀ i : ℕ, ((i:ℂ)+1)*f (i+1) =
      conj A*f i + (2*conj B)*(if i=0 then 0 else f (i-1)) := by
  intro f i
  have hd (k : ℕ) : iteratedDeriv k (fun z => C * Complex.exp (A*z+B*z^2)) 0 =
      (k.factorial:ℂ) * conj (f k) := by
    rw [← funext he]
    exact line_derivatives ha c p k
  have h := iterated_exp_quadratic C A B i
  dsimp only at h
  rw [hd,hd,hd] at h
  have h' := congrArg (starRingEnd ℂ) h
  simp only [map_add,map_mul,map_natCast,map_ofNat,starRingEnd_self_apply] at h'
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i) : (i.factorial:ℂ) ≠ 0)
  cases i <;> simp only [Nat.factorial_succ,Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul,Nat.cast_zero,Nat.succ_ne_zero,ite_false,ite_true] at h' ⊢ <;> linear_combination h'

theorem line_recurrence {a : ℂ} (ha : 0 < a.re) (c : ℂ) (p : LineH) (C A B : ℂ)
    (he : ∀ z : ℂ, ⟪p,Basis.shift ha c z⟫_ℂ = C * Complex.exp (A*z+B*z^2)) :
    let f := lineCoeff (Basis.shifted ha c) p
    ∃ u v : ℂ, ∀ i : ℕ, ((i:ℂ)+1)*f (i+1) = u*f i + v*(if i=0 then 0 else f (i-1)) :=
  ⟨conj A,2*conj B,line_recurrence_explicit ha c p C A B he⟩

end Strichartz.TripleBlock
