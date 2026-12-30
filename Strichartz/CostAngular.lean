module

public import Strichartz.CostModes
import all Strichartz.CostModes

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Spectrum

private theorem bin_shift (n l j : ℕ) (hj : j ≤ n) :
    bin n j * bin ((n:ℝ)+(l+2)+1/2) j ≤
      bin ((n:ℝ)+1) j * bin ((n:ℝ)+1+l+1/2) j := by
  induction j with
  | zero => simp [bin]
  | succ j ih =>
    have ht : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    have hpair : ((n:ℝ)-j)*((n:ℝ)+(l+2)+1/2-j) ≤ ((n:ℝ)+1-j)*((n:ℝ)+1+l+1/2-j) := by
      linarith only [Nat.cast_nonneg (α := ℝ) l]
    have he (x y : ℝ) : bin x (j+1)*bin y (j+1) =
        (bin x j * bin y j) * ((x-j)*(y-j)/(j+1:ℝ)^2) := by
      rw [bin,bin]
      field_simp
    rw [he,he]
    exact mul_le_mul (ih (by omega)) (div_le_div_of_nonneg_right hpair (sq_nonneg _))
      (div_nonneg (mul_nonneg (sub_nonneg.mpr ht) (by linarith [Nat.cast_nonneg (α := ℝ) l]))
        (sq_nonneg _))
      (mul_nonneg (bin_nonneg (by linarith)) (bin_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l])))

theorem shift (n l : ℕ) : coeff n (l+2) ≤ coeff (n+1) l := by
  unfold coeff
  rw [sum_range_succ (coeffTerm (n+1) l)]
  apply le_add_of_le_of_nonneg
  · apply sum_le_sum
    intro j hj
    simp only [coeffTerm,show 2*n+(l+2)=2*(n+1)+l by omega,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (bin_shift n l j (by simpa using hj)) (by positivity)
  · unfold coeffTerm
    apply mul_nonneg _ (by positivity)
    exact mul_nonneg (bin_nonneg le_rfl) (bin_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l]))

theorem grouped (n l : ℕ) : coeff n l ≤ coeff ((2*n+l)/2) ((2*n+l)%2) := by
  induction l using Nat.twoStepInduction generalizing n with
  | zero => simp
  | one =>
    rw [show (2*n+1)/2=n by omega, show (2*n+1)%2=1 by omega]
  | more l ih _ =>
    rw [show 2*n+(l+2)=2*(n+1)+l by omega]
    exact (shift n l).trans (ih _)

theorem last_group {n l : ℕ} (h : 46 ≤ 2*n+l) : coeff n l ≤ coeff 23 0 := by
  have h₁ := (upper_integral n l).trans (I_anti (show 2*23+1 ≤ 2*n+l+1 by omega))
  rw [← radial] at h₁
  linarith

end Strichartz.Free.Gauss.Spectrum
