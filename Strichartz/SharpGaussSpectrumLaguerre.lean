module

public import Strichartz.SharpGaussSpectrum
import all Strichartz.SharpGaussSpectrum
public import Mathlib.Data.Nat.Choose.Sum
import all Mathlib.Data.Nat.Choose.Sum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Elementary dilation formula for generalized Laguerre polynomials

This uses the finite coefficient formula, so no convergence argument
or manipulation of formal power series is needed.
-/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Spectrum

theorem bin_chain (x : ℝ) (j k : ℕ) :
    bin x j * bin (x-j) k = bin x (j+k) * ↑((j+k).choose j) := by
  induction k with
  | zero => simp [bin]
  | succ k ih =>
    have he := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq (j+k) k)
    rw [Nat.choose_symm_of_eq_add (show j+k = k+j by omega),
      show (j+k+1).choose (k+1) = (j+k+1).choose j by
        exact (Nat.choose_symm_of_eq_add (show j+k+1 = (k+1)+j by omega))] at he
    push_cast at he
    rw [bin,← Nat.add_assoc,bin,← mul_div_assoc,← mul_assoc,ih]
    push_cast
    field_simp
    linear_combination bin x (j+k) * (x-j-k) * he

theorem bin_split (α : ℝ) {n j k : ℕ} (h : j+k ≤ n) :
    bin (n+α) j * bin (↑(n-j:ℕ)+α) (n-j-k) =
      bin (n+α) (n-k) * ↑((n-k).choose j) := by
  rw [Nat.cast_sub (by omega : j ≤ n),show (n:ℝ)-j+α = n+α-j by ring,bin_chain,
    show j+(n-j-k) = n-k by omega]

private theorem triangle (F : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range (n+1), ∑ k ∈ range (n-j+1), F j k) =
      ∑ k ∈ range (n+1), ∑ j ∈ range (n-k+1), F j k := by
  let G := fun j k => if j+k ≤ n then F j k else 0
  have h₁ (j : ℕ) (hj : j ∈ range (n+1)) :
      (∑ k ∈ range (n-j+1), F j k) = ∑ k ∈ range (n+1), G j k := by
    rw [← sum_subset (s₁ := range (n-j+1)) (s₂ := range (n+1)) (f := G j)
      (range_mono (by omega)) (by
        intro k hk h
        simp only [mem_range] at hj hk h
        exact if_neg (by omega))]
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_range] at hj hk
    exact (if_pos (by omega : j+k ≤ n)).symm
  have h₂ (k : ℕ) (hk : k ∈ range (n+1)) :
      (∑ j ∈ range (n-k+1), F j k) = ∑ j ∈ range (n+1), G j k := by
    rw [← sum_subset (s₁ := range (n-k+1)) (s₂ := range (n+1)) (f := fun j => G j k)
      (range_mono (by omega)) (by
        intro j hj h
        simp only [mem_range] at hj hk h
        exact if_neg (by omega))]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hk hj
    exact (if_pos (by omega : j+k ≤ n)).symm
  rw [sum_congr rfl h₁,sum_congr rfl h₂,sum_comm]

def lag (α : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range (n+1), bin (n+α) (n-k) * ((-x)^k / (k.factorial:ℝ))

def scale (α v : ℝ) (n j : ℕ) :=
  bin (n+α) j * (1-v)^j * v^(n-j)

theorem lag_scale (α v : ℝ) (n : ℕ) (x : ℝ) :
    lag α n (v*x) = ∑ j ∈ range (n+1), scale α v n j * lag α (n-j) x := by
  unfold lag
  simp only [Finset.mul_sum]
  rw [triangle (fun j k => scale α v n j *
    (bin (↑(n-j:ℕ)+α) (n-j-k) * ((-x)^k / (k.factorial:ℝ)))) n]
  refine sum_congr rfl fun k hk => ?_
  have hm : (∑ j ∈ range (n-k+1), (1-v)^j * v^(n-k-j) * ↑((n-k).choose j)) = 1 := by
    rw [← add_pow,sub_add_cancel,one_pow]
  conv_lhs => rw [← mul_one (bin _ _ * _),← hm,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj hk
  have he := bin_split α (n := n) (j := j) (k := k) (by omega)
  unfold scale
  rw [show v^(n-j) = v^(n-k-j)*v^k by rw [← pow_add,show n-k-j+k = n-j by omega],
    show -(v*x) = v*(-x) by ring,mul_pow]
  linear_combination - ((-x)^k / (k.factorial:ℝ)) * (1-v)^j * v^(n-k-j) * v^k * he

end Strichartz.Free.Gauss.Spectrum
