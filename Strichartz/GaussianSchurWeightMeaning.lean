module

public import Strichartz.GaussianSchurRoots
import all Strichartz.GaussianSchurRoots

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The signed integer mass bounds the actual Gaussian Bernstein integral. -/
noncomputable section
open Finset Real
namespace Strichartz.GaussianMoments.SchurTree

theorem alternating_root_upper (j k : ℕ) (hj : j ≤ 512) :
    (-1:ℝ)^k*√(3/(3+2*(j:ℝ))) ≤
      (-1:ℝ)^k*((rootValue j+(if k%2=0 then 1 else 0):ℕ):ℝ)/Certificate.scale := by
  have hb := root_bounds j hj
  by_cases hk : k%2=0
  · have he : Even k := Nat.even_iff.mpr hk
    simpa only [hk,ite_true,he.neg_one_pow,one_mul] using hb.2
  · have ho : Odd k := Nat.odd_iff.mpr (by omega)
    simpa only [hk,ite_false,Nat.add_zero,ho.neg_one_pow,neg_one_mul,neg_div] using
      neg_le_neg hb.1

theorem upper_mass_bound (j : ℕ) (hj : j ≤ 512) :
    weight 512 j ≤ (upperMass j:ℝ)/Certificate.scale := by
  have he : (upperMass j:ℝ) = (Nat.choose 512 j:ℝ)*
      ∑ k ∈ range (512-j+1), ((512-j).choose k:ℝ)*(-1:ℝ)^k*
        ((rootValue (j+k)+(if k%2=0 then 1 else 0):ℕ):ℝ) := by
    unfold upperMass
    push_cast
    simp only [fast_choose_eq]
  rw [he,Finset.mul_sum,Finset.sum_div,weight_formula]
  apply sum_le_sum
  intro k hk
  have ht : j+k ≤ 512 := by simp only [mem_range] at hk; omega
  have h := mul_le_mul_of_nonneg_left (alternating_root_upper (j+k) k ht)
    (show 0 ≤ (Nat.choose 512 j:ℝ)*((512-j).choose k:ℝ) by positivity)
  convert h using 1 <;> ring

end Strichartz.GaussianMoments.SchurTree
