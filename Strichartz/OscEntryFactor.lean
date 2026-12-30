module

public import Strichartz.OscExtractDefs
import all Strichartz.OscExtractDefs
public import Strichartz.SignPlaneMatrix
import all Strichartz.SignPlaneMatrix

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Identification of a circular coefficient with a Schur matrix entry.
The two lowering indices leave equal residual degrees. Their common value
is precisely the binomial summation index in the real matrix entry. -/
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Projection.Schur (C C_pos V entry atom)

private theorem root_normalization (l i j : ℕ) :
    √(((i+l).factorial:ℝ)*i.factorial*(j+l).factorial*j.factorial) =
      (C l i / (√(C l i) * √(C l j))) * i.factorial * (j+l).factorial := by
  have h (k : ℕ) : ((k+l).factorial:ℝ) = C l k * l.factorial * k.factorial := by
    have h₀ := Nat.choose_mul_factorial_mul_factorial (show l ≤ k+l by omega)
    rw [Nat.add_sub_cancel] at h₀
    unfold C
    exact_mod_cast h₀.symm
  have hf (k : ℕ) : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hi := C_pos l i
  have hj := C_pos l j
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (by positivity),h i,h j,mul_pow,mul_pow,div_pow,mul_pow (√(C l i)),
    sq_sqrt hi.le,sq_sqrt hj.le]
  field_simp

private theorem choose_eq {n k : ℕ} (h : k ≤ n) :
    (n.choose k:ℂ) = n.factorial / ((k.factorial:ℂ) * (n-k).factorial) := by
  have hf (j : ℕ) : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  rw [eq_div_iff (mul_ne_zero (hf _) (hf _)),← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private theorem phase_factor {r : ℂ} (hr : ‖r‖ = 1) {i j t : ℕ} (hi : t ≤ i) (hj : t ≤ j) :
    (-conj r)^(i-t) * (-r)^(j-t) = (-conj r)^i * (-r)^j := by
  have he : (-conj r) * (-r) = 1 := by rw [neg_mul_neg,Complex.conj_mul',hr]; simp
  calc
    _ = ((-conj r)^(i-t) * (-r)^(j-t)) * ((-conj r) * (-r))^t := by simp [he]
    _ = _ := by
      rw [mul_pow,mul_mul_mul_comm,← pow_add,← pow_add,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]

private theorem residual (p : ℝ) {r : ℂ} (hr : ‖r‖ = 1) (l : ℕ)
    {i j t : ℕ} (hi : t ≤ i) (hj : t ≤ j) :
    ((i.factorial:ℂ) * (j+l).factorial) *
      (((-(p:ℂ)*conj r)^(i-t) / (i-t).factorial) * ((-(p:ℂ)*r)^(j-t) / (j-t).factorial) *
        ((1-(p:ℂ))^((t+l)+t) / ((↑(t+l).factorial:ℂ) * ↑t.factorial))) =
    ((-conj r)^i * (-r)^j) * ↑(atom p i t * atom p (j+l) (t+l)) := by
  rw [show -(p:ℂ) * conj r = (p:ℂ) * (-conj r) by ring,
    show -(p:ℂ) * r = (p:ℂ) * (-r) by ring,mul_pow,mul_pow,← phase_factor hr hi hj]
  unfold atom
  push_cast
  rw [choose_eq hi,choose_eq (show t+l ≤ j+l by omega),Nat.add_sub_add_right,pow_add]
  ring

private theorem residual_sum (p : ℝ) {r : ℂ} (hr : ‖r‖ = 1) (l i j t : ℕ) (ht : t ≤ i) :
    ((i.factorial:ℂ) * (j+l).factorial) * (∑ g ∈ range (j+1),
      if t+l = j+l-g ∧ t = j-g then
        ((-(p:ℂ)*conj r)^(i-t) / (i-t).factorial) * ((-(p:ℂ)*r)^g / g.factorial) *
          ((1-(p:ℂ))^((t+l)+t) / ((↑(t+l).factorial:ℂ) * ↑t.factorial))
      else 0) =
    ((-conj r)^i * (-r)^j) * ↑(atom p i t * atom p (j+l) (t+l)) := by
  rcases le_or_gt t j with h|h
  · rw [sum_eq_single (j-t)]
    · rw [if_pos (by omega)]
      exact residual p hr l ht h
    · intro k hk hne
      rw [mem_range] at hk
      exact if_neg (by omega)
    · simp
  · rw [sum_eq_zero,Projection.Schur.atom_eq_zero (show j+l < t+l by omega)]
    · simp
    · intro k _
      exact if_neg (by omega)

theorem extract_positive (p : ℝ) {r : ℂ} (hr : ‖r‖ = 1) (l i j : ℕ) :
    extract (↑p) r (i+l) i (j+l) j =
      (-conj r)^i * (-r)^j * ↑(V p l i j) := by
  let F := fun h : ℕ => ∑ g ∈ range (j+1),
      if i+l-h = j+l-g ∧ i-h = j-g then
        ((-(p:ℂ)*conj r)^h / h.factorial) * ((-(p:ℂ)*r)^g / g.factorial) *
          ((1-(p:ℂ))^((i+l-h)+(i-h)) / ((↑(i+l-h).factorial:ℂ) * ↑(i-h).factorial))
      else 0
  have hs := sum_range_reflect F (i+1)
  rw [Nat.add_sub_cancel] at hs
  rw [extract,min_eq_right (show i ≤ i+l by omega),min_eq_right (show j ≤ j+l by omega),
    ← hs,root_normalization,V,entry,Complex.ofReal_div,Complex.ofReal_mul (C l i) _,Complex.ofReal_sum]
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  rw [mul_sum,mul_sum,Finset.sum_div,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range_succ_iff] at ht
  have hh := residual_sum p hr l i j t ht
  unfold F
  rw [show i+l-(i-t) = t+l by omega,Nat.sub_sub_self ht,Complex.ofReal_div]
  linear_combination (↑(C l i):ℂ) / ↑(√(C l i) * √(C l j)) * hh

end Strichartz.Free.Gauss.Signed.Coordinates
