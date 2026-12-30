module

public import Strichartz.SharpGaussSpectrumBin
import all Strichartz.SharpGaussSpectrumBin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The optimal quadratic bound after removing the Gaussian tangent modes

The indices are the radial Laguerre degree n and the spherical harmonic
order l, so the total degree is 2n+l. The ground state, linear modes and
radial quadratic mode are excluded. The bound is attained at (n,l)=(2,0).
-/
noncomputable section
namespace Strichartz.Free.Gauss.Spectrum

def Allowed (n l : ℕ) : Prop := 2 ≤ 2*n+l ∧ (n ≠ 1 ∨ l ≠ 0)

theorem quadratic_harmonic : coeff 0 2 = 9/25 := by
  norm_num [coeff,coeffTerm,bin,Finset.sum_range_succ]

theorem cubic_harmonic : coeff 0 3 = 27/125 := by
  norm_num [coeff,coeffTerm,bin,Finset.sum_range_succ]

theorem cubic_linear : coeff 1 1 = 57/125 := by
  norm_num [coeff,coeffTerm,bin,Finset.sum_range_succ]

theorem quartic_radial : coeff 2 0 = 4656/10000 := by
  have h := radial 2
  rw [show 2*2+1 = (5:ℕ) from rfl,I_five] at h
  linarith only [h]

/-- Odd and even degrees obey the same integral majorant. -/
theorem high {n l : ℕ} (h : 4 ≤ 2*n+l) : coeff n l ≤ 4656/10000 := by
  have h₁ := (upper_integral n l).trans (I_anti (show 5 ≤ 2*n+l+1 by omega))
  rw [I_five] at h₁
  linarith only [h₁]

theorem coeff_bound {n l : ℕ} (h : Allowed n l) : coeff n l ≤ 4656/10000 := by
  by_cases hd : 4 ≤ 2*n+l
  · exact high hd
  unfold Allowed at h
  have : (n = 0 ∧ l = 2) ∨ (n = 0 ∧ l = 3) ∨ (n = 1 ∧ l = 1) := by omega
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [quadratic_harmonic]; norm_num
  · rw [cubic_harmonic]; norm_num
  · rw [cubic_linear]; norm_num

variable {ι : Type*} {n l : ι → ℕ} {p : ι → ℝ} {A M : ℝ}

theorem weighted_sum (ha : ∀ i, Allowed (n i) (l i)) (hp : ∀ i, 0 ≤ p i)
    (hm : HasSum p M) (hA : HasSum (fun i => coeff (n i) (l i) * p i) A) :
    A ≤ 4656/10000 * M :=
  hasSum_le (fun i => mul_le_mul_of_nonneg_right (coeff_bound (ha i)) (hp i))
    hA (hm.mul_left _)

theorem weighted_tsum (ha : ∀ i, Allowed (n i) (l i)) (hp : ∀ i, 0 ≤ p i)
    (hm : HasSum p M) :
    Summable (fun i => coeff (n i) (l i) * p i) ∧
      (∑' i, coeff (n i) (l i) * p i) ≤ 4656/10000 * M := by
  have h := Summable.of_nonneg_of_le (fun i => mul_nonneg (coeff_nonneg (n i) (l i)) (hp i))
    (fun i => mul_le_mul_of_nonneg_right (coeff_bound (ha i)) (hp i))
    (hm.mul_left _).summable
  exact ⟨h,weighted_sum ha hp hm h.hasSum⟩

end Strichartz.Free.Gauss.Spectrum
