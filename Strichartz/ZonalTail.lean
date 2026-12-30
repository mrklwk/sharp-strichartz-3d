module

public import Strichartz.ZonalBessel
import all Strichartz.ZonalBessel
public import Strichartz.ZonalScale
import all Strichartz.ZonalScale

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The full cubic operator estimate for all output degrees at least 28.
The proof passes through the rational rotation coefficients and is
uniform in the set of packets and their complex coefficients. -/
noncomputable section
open Finset Real
namespace Strichartz.Free.Gauss.Zonal
open Spectrum PolynomialTest Tensor

def upper (d : ℕ) := (25/24:ℝ)*√(25/24)*Cost.Radial.bound (d/2)

theorem upper_nn (d : ℕ) : 0 ≤ upper d :=
  mul_nonneg (by positivity) (mul_nonneg (Cost.Radial.weight_nn _)
    (mul_nonneg (by norm_num) (Cost.Radial.J_nn _)))

theorem upper_square (d : ℕ) : upper d ^ 2 = Cost.Radial.square (d/2) := by
  rw [upper,Cost.Radial.square,mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 25/24)]
  ring

theorem rates (d n : ℕ) (hn : n ≤ d/2) : rateSum d n ≤ upper d := by
  obtain ⟨l,rfl⟩ : ∃ l, d = 2*n+l := ⟨d-2*n,by omega⟩
  refine (rate_sum_bound n l).trans ?_
  rw [div_le_iff₀ (normSq_pos n l)]
  refine (mul_le_mul_of_nonneg_left (bessel n l) (Cost.Radial.weight_nn _)).trans_eq ?_
  unfold upper Cost.Radial.bound
  ring

variable (S : Finset R3) (z : R3 → ℂ)

theorem degree_estimate (d : ℕ) :
    rowValue S z d ^ 2 ≤ upper d * degreeMass S z d * convolution S z d :=
  row_bound S z d _ (upper_nn d) (rates d)

theorem degree_fourth (d : ℕ) :
    rowValue S z d ^ 4 ≤ Cost.Radial.square (d/2)*(convolution S z d * degreeMass S z d)^2 := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (degree_estimate S z d) 2
  rwa [← pow_mul,show 2*2=4 by rfl,mul_assoc,mul_comm (degreeMass S z d),mul_pow,upper_square] at h

theorem large_row (d : ℕ) (hd : 28 ≤ d) :
    rowValue S z d ^ 2 ≤ 47/50 * degreeMass S z d * convolution S z d := by
  apply row_bound S z d _ (by norm_num)
  intro n hn
  refine (rates d n hn).trans ?_
  apply (sq_le_sq₀ (upper_nn _) (by norm_num)).mp
  rw [upper_square]
  exact (Cost.Radial.tail hd).le

theorem ordinary_row (d : ℕ) (hd : 4 ≤ d) :
    rowValue S z d ^ 2 ≤ degreeMass S z d * convolution S z d := by
  rw [← one_mul (degreeMass S z d)]
  apply row_bound S z d _ zero_le_one
  intro n hn
  refine (rates d n hn).trans ?_
  apply (sq_le_sq₀ (upper_nn _) zero_le_one).mp
  rw [upper_square,one_pow]
  exact (Cost.Radial.one hd).le

theorem mass_cancel (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (i : ℕ) (h : i < 2) : degreeMass S z i = 0 := by
  have hz (a : R3 → ℝ) (ha : Cancel S a) : G S a i = 0 := by
    rw [G_eq]
    refine sum_eq_zero fun n hn => weight_zero S a ha n (i-2*n) (by
      rw [mem_range] at hn
      unfold Allowed
      omega)
  rw [degreeMass,hz _ hr,hz _ hi,zero_add]

end Strichartz.Free.Gauss.Zonal
