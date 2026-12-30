module

public import Strichartz.SharpGaussMargin
import all Strichartz.SharpGaussMargin
public import Mathlib.Analysis.Real.Sqrt
import all Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
import all Mathlib.Tactic.FieldSimp

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # From the Gaussian test to a quantitative estimate of the error

First use the uniform margin to bound the loss in the constant and enter
the short interval. Applying its larger margin gives the linear bound on
the squared relative remainder. We retain the unnormalized deficit d.
-/
noncomputable section
namespace Strichartz.Free.Gauss

private theorem cross_le {K d s t : ℝ} (hK : 0 < K) (he : 0 ≤ d)
    (hs : 0 ≤ s) (ht : 0 < t) :
    Real.sqrt (2*K*d)*Real.sqrt s ≤ K*s/t + d*t/2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hs]
  have hm : (K*s/t)*(d*t/2) = K*s*d/2 := by field_simp
  linarith only [hm,sq_nonneg (K*s/t-d*t/2)]

theorem compare {K G d s : ℝ} (hK : 0 < K) (hKG : G ≤ K) (he : 0 ≤ d)
    (hd : d ≤ K/10^14) (hs : 0 ≤ s) (hu : s ≤ 809/191)
    (hh : lower s * K ≤ upper s * G +
      (1+s)^(2/3:ℝ)*(d+Real.sqrt (2*K*d)*Real.sqrt s)) :
    K-G ≤ 180000*d ∧ K*s ≤ 676*d := by
  have hb := mul_le_mul_of_nonneg_right (upper_floor hs) (sub_nonneg.mpr hKG)
  have herr : 0 ≤ d+Real.sqrt (2*K*d)*Real.sqrt s := by positivity
  have h₀ := mul_le_mul_of_nonneg_right (factor_le hs hu) herr
  have h₁ := mul_le_mul_of_nonneg_right (margin hs hu) hK.le
  have h₂ := cross_le hK he hs (show (0:ℝ) < 80000 by norm_num)
  have hcoarse : 9/10*(K-G) + K*s/20000 ≤ 160004*d := by
    linarith only [hh,hb,h₀,h₁,h₂]
  refine ⟨by linarith only [hcoarse,he,mul_nonneg hK.le hs],?_⟩
  have hsmall : s ≤ 36/1000000 := by
    apply le_of_mul_le_mul_left _ hK
    linarith only [hcoarse,hKG,hd,hK]
  have h₃ := mul_le_mul_of_nonneg_right (factor_le_small hs hsmall) herr
  have h₄ := mul_le_mul_of_nonneg_right (margin_small hs hsmall) hK.le
  have h₅ := cross_le hK he hs (show (0:ℝ) < 36 by norm_num)
  linarith only [hh,hb,hKG,h₃,h₄,h₅,he]

end Strichartz.Free.Gauss
