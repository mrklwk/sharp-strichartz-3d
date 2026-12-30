module

public import Strichartz.SharpGaussMargin
import all Strichartz.SharpGaussMargin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The chord for the improved overlap threshold 8/25. -/
noncomputable section
namespace Strichartz.Free.Gauss

private theorem square_chord {s : ℝ} (hs : 3/5 ≤ s) (hu : s ≤ 17/8) :
    34/25 + 777/1525 * (s-3/5) ≤ (1+s)^(2/3:ℝ) := by
  apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
  rw [← Real.rpow_mul_natCast (by linarith only [hs] : 0 ≤ 1+s),
    show (2/3:ℝ)*↑(3:ℕ) = 2 by norm_num,Real.rpow_two]
  have h₀ := sub_nonneg.mpr hs
  have h₁ := sub_nonneg.mpr hu
  linarith only [h₀,h₁,mul_nonneg h₀ h₁,mul_nonneg (sq_nonneg (s-3/5)) h₁]

theorem square_margin {s : ℝ} (hs : 3/5 ≤ s) (hu : s ≤ 17/8) :
    9767/10000 + (394304/1000000*s + 61696/1000000*(3/5)) + 1/5000 ≤
      (1 - 4267/100000*(1+s))*(1+s)^(2/3:ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (square_chord hs hu)
    (by linarith only [hu] : 0 ≤ 1 - 4267/100000*(1+s)))
  linarith only [hs,hu,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]

end Strichartz.Free.Gauss
