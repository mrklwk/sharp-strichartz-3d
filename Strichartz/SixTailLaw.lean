module

public import Strichartz.SixEnergyBase
import all Strichartz.SixEnergyBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Law of the sum of energies in the remaining n planar slots,
including the empty sum. -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Stability.Six

def tailLaw : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => law n

instance tailLaw_sigmaFinite (n : ℕ) : SigmaFinite (tailLaw n) := by
  cases n <;> simp only [tailLaw] <;> infer_instance

end Strichartz.Free.Stability.Six
