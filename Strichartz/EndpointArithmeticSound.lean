module

public import Strichartz.SquareRootBounds
import all Strichartz.SquareRootBounds

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact rational soundness of a checked quotient numerator.
This permits a verifier to use multiplication instead of division. -/
namespace Strichartz.GaussianMoments
open Real

theorem quotient_certificate {w b Q a S p L : ℕ}
    (hQ : 0 < Q) (hS : 0 < S) (hp : 0 < p) (hL : 0 < L)
    (h : w*b*Q ≤ a*S*p*L) :
    ((w:ℝ)/S)*(b:ℝ)/((p:ℝ)*L) ≤ (a:ℝ)/Q := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  apply (div_le_div_iff₀ (mul_pos hp' hL') hQ').mpr
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ hS').mpr
  have h' : (w:ℝ)*b*Q ≤ (a:ℝ)*S*p*L := by exact_mod_cast h
  nlinarith only [h']

theorem ceiling_certificate {n d a : ℕ} (hd : 0 < d) (h : n ≤ a*d) :
    (n+d-1)/d ≤ a := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_mul]
  omega

end Strichartz.GaussianMoments
