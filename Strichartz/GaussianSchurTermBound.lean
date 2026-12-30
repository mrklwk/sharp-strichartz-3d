module

public import Strichartz.GaussianSchurArithmetic
import all Strichartz.GaussianSchurArithmetic
public import Strichartz.GaussianSchurWeightBound
import all Strichartz.GaussianSchurWeightBound

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Soundness of each checked positive Bernstein quotient. -/
noncomputable section
set_option maxRecDepth 4096
open Finset Real
namespace Strichartz.GaussianMoments.SchurTree

theorem checked_denominator_lower {i j a : ℕ} (h : termCheck i j a = true) :
    1/(commonDenominator:ℝ) ≤ denominatorCoefficient i j := by
  have hp := (term_check_sound h).1
  have hp' : (1:ℝ) ≤ (positiveDenominator i j:ℝ) := by exact_mod_cast hp
  exact (div_le_div_of_nonneg_right hp' (by norm_num [commonDenominator])).trans
    (denominator_lower i j)

theorem checked_denominator_pos {i j a : ℕ} (h : termCheck i j a = true) :
    0 < denominatorCoefficient i j :=
  (by norm_num [commonDenominator] : (0:ℝ) < 1/commonDenominator).trans_le
    (checked_denominator_lower h)

-- Certificate.scale is 2^1024. Evaluate it during the positivity proof.
set_option exponentiation.threshold 1024 in
theorem checked_term_bound {i j a : ℕ} (hj : j ≤ 512) (h : termCheck i j a = true) :
    weight 512 j*(numeratorCoefficient i j)^2/denominatorCoefficient i j ≤
      (a:ℝ)/quotientScale := by
  obtain ⟨hp,he⟩ := term_check_sound h
  have hpn : 0 < (positiveDenominator i j).toNat := by omega
  have hpcast : ((positiveDenominator i j).toNat:ℝ) = (positiveDenominator i j:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hp.le
  have hq := quotient_certificate (by norm_num [quotientScale])
    (by unfold Certificate.scale; positivity) hpn (by norm_num [commonDenominator]) he
  have hl : (0:ℝ) < (positiveDenominator i j:ℝ)/commonDenominator :=
    div_pos (by exact_mod_cast hp) (by norm_num [commonDenominator])
  have hw := actual_weight_upper j hj
  have hs := numerator_square_bound i j
  have hnum := mul_le_mul hw hs (sq_nonneg _) (by positivity)
  have hden := denominator_lower i j
  have hd := div_le_div₀ (by positivity) hnum hl hden
  apply hd.trans
  convert hq using 1
  rw [hpcast]
  field_simp

end Strichartz.GaussianMoments.SchurTree
