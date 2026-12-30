module

public import Strichartz.SharpGaussSpectrumCos
import all Strichartz.SharpGaussSpectrumCos

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Comparing every angular block with the cosine moments

The two generalized binomial coefficients in each Laguerre coefficient
have fixed sum of their upper indices. Moving those indices closer
together increases the product, even for a half-integral radial index.
-/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Spectrum

theorem bin_pair (x : ℝ) (j : ℕ) :
    bin x j * bin (x+1/2) j = bin (2*x+1) (2*j) * cosMoment (2*j) := by
  induction j with
  | zero => simp [bin,cosMoment_zero]
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega,bin,bin,bin,bin,cosMoment_step]
    rw [show bin x j * (x - ↑j) / (↑j+1) * (bin (x+1/2) j * (x + 1/2 - ↑j) / (↑j+1)) =
      bin x j * bin (x+1/2) j * ((x-↑j)*(x+1/2-↑j)/(↑j+1)^2) by field_simp,ih]
    push_cast
    field_simp
    ring

theorem pair_upper (n l j : ℕ) (hj : j ≤ n) :
    bin n j * bin ((n:ℝ)+l+1/2) j ≤
      bin ((n:ℝ)+l/2) j * bin ((n:ℝ)+l/2+1/2) j := by
  induction j with
  | zero => simp [bin]
  | succ j ih =>
    have ht : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    have hpair : ((n:ℝ)-j)*((n:ℝ)+l+1/2-j) ≤ ((n:ℝ)+l/2-j)*((n:ℝ)+l/2+1/2-j) := by
      linarith only [sq_nonneg (l:ℝ),Nat.cast_nonneg (α := ℝ) l]
    have he (x y : ℝ) : bin x (j+1)*bin y (j+1) =
        (bin x j * bin y j) * ((x-j)*(y-j)/(j+1:ℝ)^2) := by
      rw [bin,bin]
      field_simp
    rw [he,he]
    exact mul_le_mul (ih (by omega)) (div_le_div_of_nonneg_right hpair (sq_nonneg _))
      (div_nonneg (mul_nonneg (sub_nonneg.mpr ht) (by linarith [Nat.cast_nonneg (α := ℝ) l]))
        (sq_nonneg _))
      (mul_nonneg (bin_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l]))
        (bin_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l])))

def coeffTerm (n l j : ℕ) :=
  bin n j * bin ((n:ℝ)+l+1/2) j *
    ((3/5:ℝ)^(2*n+l-2*j) * (2/5:ℝ)^(2*j))

def coeff (n l : ℕ) := ∑ j ∈ range (n+1), coeffTerm n l j

theorem coeff_nonneg (n l : ℕ) : 0 ≤ coeff n l := by
  refine sum_nonneg fun j hj => ?_
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  exact mul_nonneg (mul_nonneg (bin_nonneg hj') (bin_nonneg (by
    linarith [Nat.cast_nonneg (α := ℝ) l]))) (by positivity)

private theorem factor_term (n l j : ℕ) (hj : j ≤ n) :
    term (2*n+l+1) (2*j) = (3/5) *
      (bin ((n:ℝ)+l/2) j * bin ((n:ℝ)+l/2+1/2) j *
        ((3/5:ℝ)^(2*n+l-2*j) * (2/5:ℝ)^(2*j))) := by
  unfold term
  rw [bin_pair,show 2*((n:ℝ)+l/2)+1 = ↑(2*n+l+1:ℕ) by push_cast; ring,
    show 2*n+l+1-2*j = (2*n+l-2*j)+1 by omega,pow_succ]
  ring

private theorem even_sum (k m : ℕ) :
    (∑ i ∈ range (2*m), term k i) = ∑ j ∈ range m, term k (2*j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun j => term k (2*j))]
    simp [term,cosMoment_odd]

theorem radial (n : ℕ) : (3/5) * coeff n 0 = I (2*n+1) := by
  rw [I_sum,show 2*n+1+1 = 2*(n+1) by omega,even_sum,coeff,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simpa [coeffTerm] using (factor_term n 0 j (Nat.le_of_lt_succ (mem_range.mp hj))).symm

theorem upper_integral (n l : ℕ) : (3/5) * coeff n l ≤ I (2*n+l+1) := by
  rw [I_sum,coeff,Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ range (n+1), term (2*n+l+1) (2*j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [factor_term n l j hj',coeffTerm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pair_upper n l j hj') (by positivity)) (by norm_num)
    _ ≤ _ := by
      rw [← even_sum]
      refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i hi _ => ?_
      exact term_nonneg (Nat.le_of_lt_succ (mem_range.mp hi))

end Strichartz.Free.Gauss.Spectrum
