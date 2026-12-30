module

public import Strichartz.FourBlockHigh
import all Strichartz.FourBlockHigh

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset
open scoped ComplexConjugate

theorem unweighted (n : ℕ) (hn : 5 ≤ n) (H : ℕ → ℂ) (x y : ℂ) :
    ‖∑ b ∈ range (n+1), amp n b x y*H b‖^2 ≤
      (‖x‖^2+‖y‖^2)*(∑ b ∈ range (n+1),‖H b‖^2) := by
  have h := moment n 0 (by omega) x y
  simp only [K0,one_pow,mul_one,Nat.choose_zero_right,Nat.cast_one] at h
  have he := norm_sum_le (range (n+1)) (fun b => amp n b x y*H b)
  simp only [norm_mul] at he
  rw [← h]
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    (sum_mul_sq_le_sq_mul_sq _ (fun b => ‖amp n b x y‖) (fun b => ‖H b‖))

theorem bessel (n : ℕ) (hn : 5 ≤ n) (H : ℕ → ℂ) :
    pureMass n H ≤ ∑ b ∈ range (n+1),‖H b‖^2 := by
  have he : ∀ x y : ℂ, (∑ b ∈ range (n+1), amp n b x y*H b) =
      first n H*x + second n H*y := by
    intro x y
    rw [first,second,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold amp
    ring
  have hw := unweighted n hn H (conj (first n H)) (conj (second n H))
  rw [he,Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,← Complex.sq_norm,← Complex.sq_norm,Complex.norm_conj,
    Complex.norm_conj] at hw
  have hp : 0 ≤ pureMass n H := by unfold pureMass;positivity
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    exact sum_nonneg fun b _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ h
  unfold pureMass
  linarith only [hw]


theorem split_norm (x y : ℂ) : ‖x‖^2 ≤ 5/2*‖x-y‖^2 + 5/3*‖y‖^2 := by
  have h := norm_add_le (x-y) y
  rw [sub_add_cancel] at h
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (3*‖x-y‖-2*‖y‖)]

theorem split_pure (n : ℕ) (hn : 5 ≤ n) (F G : ℕ → ℂ) :
    pureMass n F ≤ 5/2*(∑ b ∈ range (n+1),‖F b-G b‖^2) + 5/3*pureMass n G := by
  have h := bessel n hn (fun b => F b-G b)
  simp only [pureMass,first,second,mul_sub,sum_sub_distrib] at h
  unfold pureMass first second
  have a := split_norm (first n F) (first n G)
  have b := split_norm (second n F) (second n G)
  unfold first at a
  unfold second at b
  linarith only [a,b,h]

end Strichartz.Free.Stability.Hermite.Four
