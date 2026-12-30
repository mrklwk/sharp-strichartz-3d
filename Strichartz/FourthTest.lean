module

public import Strichartz.FourthForm
import all Strichartz.FourthForm

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Complete the polynomial moment test at cutoff four for arbitrary
point sets and complex weights. The same cancellation gives a reduction
at every higher cutoff. -/
noncomputable section
open Real
namespace Strichartz.Free.Gauss.PolynomialTest
open Tensor

private theorem algebra {x y m c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : x+y ≤ m)
    (h : (40000*c)^2 ≤ 17496*384*y*(8*x)^2) :
    (172/1000*c)^2 ≤ m * (35/1000*(x+y))^2 := by
  have h₁ : 27*x^2*y ≤ 4*(x+y)^3 := by
    linarith only [mul_nonneg (sq_nonneg (x-2*y)) (show 0 ≤ 4*x+y by positivity)]
  have h₂ := mul_le_mul_of_nonneg_right hm (sq_nonneg (x+y))
  linarith only [h₁,h₂,h,mul_nonneg (sq_nonneg x) hy]

variable (S : Finset R3) (z : R3 → ℂ)

theorem fourth_reserve (N : ℕ) (hn : 4 ≤ N)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im)) :
    172/1000*|cubic S z 4| ≤ √(mass S z N)*(35/1000*(degreeMass S z 2+degreeMass S z 4)) := by
  have hx := degreeMass_nonneg S z 2
  have hy := degreeMass_nonneg S z 4
  have hm := even_sum S z N hn
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_abs,← mul_pow,mul_pow (√_),sq_sqrt ((add_nonneg hx hy).trans hm)]
  exact algebra hx hy hm (Fourth.cauchy S z hr hi)

theorem four_valid (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hc : column S z ≤ 3/5) :
    Valid (mass S z 4) (second S z 4) (cubic S z 4) := by
  have hx := degreeMass_nonneg S z 2
  have hy := degreeMass_nonneg S z 4
  have hm := (add_nonneg hx hy).trans (four_sum S z)
  have hd := four_margin S z hr hi hc
  refine ⟨by linarith only [hd,hx,hy],?_⟩
  have h := algebra hx hy (four_sum S z) (Fourth.cauchy S z hr hi)
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [hd,hx,hy]) 2) hm)

end Strichartz.Free.Gauss.PolynomialTest
