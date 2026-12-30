module

public import Strichartz.FourBlockMoments
import all Strichartz.FourBlockMoments

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The two Cartesian pure powers within one plane. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset Real
open scoped ComplexConjugate

theorem weighted (n : ℕ) (hn : 5 ≤ n) (H : ℕ → ℂ) (x y : ℂ) :
    ‖∑ b ∈ range (n+1), amp n b x y*H b‖^2 ≤
      3/2*(‖x‖^2+‖y‖^2)*(∑ b ∈ range (n+1),fee n b*‖H b‖^2) := by
  let f (b : ℕ) := ‖amp n b x y‖/√(fee n b)
  let g (b : ℕ) := √(fee n b)*‖H b‖
  have he : ‖∑ b ∈ range (n+1), amp n b x y*H b‖ ≤ ∑ b ∈ range (n+1),f b*g b := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun b _ => ?_)
    have hp := sqrt_pos.mpr (fee_pos n b)
    rw [norm_mul]
    unfold f g
    field_simp
  have hf : ∑ b ∈ range (n+1),f b^2 ≤ 3/2*(‖x‖^2+‖y‖^2) := by
    refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) (fee_moment n hn x y)
    rw [show f b=‖amp n b x y‖/√(fee n b) by rfl,div_pow,sq_sqrt (fee_pos n b).le,div_eq_mul_inv]
  have hg : ∑ b ∈ range (n+1),g b^2 = ∑ b ∈ range (n+1),fee n b*‖H b‖^2 :=
    sum_congr rfl fun b _ => by unfold g;rw [mul_pow,sq_sqrt (fee_pos n b).le]
  rw [← hg]
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    ((sum_mul_sq_le_sq_mul_sq _ f g).trans (mul_le_mul_of_nonneg_right hf (by positivity)))

def first (n : ℕ) (H : ℕ → ℂ) := ∑ b ∈ range (n+1), amp n b 1 0 * H b
def second (n : ℕ) (H : ℕ → ℂ) := ∑ b ∈ range (n+1), amp n b 0 1 * H b
def pureMass (n : ℕ) (H : ℕ → ℂ) := ‖first n H‖^2 + ‖second n H‖^2

theorem dual (n : ℕ) (hn : 5 ≤ n) (H : ℕ → ℂ) :
    pureMass n H ≤ 3/2*(∑ b ∈ range (n+1),fee n b*‖H b‖^2) := by
  have he : ∀ x y : ℂ, (∑ b ∈ range (n+1), amp n b x y*H b) =
      first n H*x + second n H*y := by
    intro x y
    rw [first,second,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold amp
    ring
  have hw := weighted n hn H (conj (first n H)) (conj (second n H))
  rw [he,Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,← Complex.sq_norm,← Complex.sq_norm,Complex.norm_conj,
    Complex.norm_conj] at hw
  have hp : 0 ≤ pureMass n H := by unfold pureMass;positivity
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg (by norm_num) (sum_nonneg fun b _ => mul_nonneg (fee_pos n b).le (sq_nonneg _))
  apply le_of_mul_le_mul_left _ h
  unfold pureMass
  linarith only [hw]

def head (n : ℕ) (u : ℕ → ℕ → ℂ) (b : ℕ) := synthesis (n-b) b (u b) (0,0)

theorem plane_bound (n : ℕ) (hn : 5 ≤ n) (u : ℕ → ℕ → ℂ) :
    pureMass n (head n u) ≤ 3/2*
      (∑ b ∈ range (n+1),(energy (n-b) b 1 (u b) + energy (n-b) b 2 (u b))) := by
  refine (dual n hn _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun b hb => ?_) (by norm_num))
  have he := Nat.sub_add_cancel (mem_range_succ_iff.mp hb)
  have ht := local_bound (n-b) b (by omega) (u b)
  rwa [he] at ht

end Strichartz.Free.Stability.Hermite.Four
