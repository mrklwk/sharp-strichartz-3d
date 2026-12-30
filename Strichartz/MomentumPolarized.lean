module

public import Strichartz.MomentumFree
import all Strichartz.MomentumFree
public import Strichartz.PolarOsc
import all Strichartz.PolarOsc

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Projected oscillator moments on two dense families -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Collision
open Polar

theorem polarized_plane : PolarizedPlane (good Plane₂) (generators Plane₂) := by
  intro p hp q hq r hr s hs
  have h := pair_free hp hq hr hs
  obtain ⟨hi,he⟩ := pair_angular p q r s h.1
  refine ⟨hi,he.trans ?_⟩
  rw [h.2,← mul_assoc]
  norm_num

theorem polarized_line : PolarizedLine (good ℝ) (generators ℝ) := by
  intro p hp q hq r hr a ha b hb c hc
  have h := triple_free hp hq hr ha hb hc
  obtain ⟨hi,he⟩ := triple_angular p q r a b c h.1
  refine ⟨hi,he.trans ?_⟩
  rw [h.2,← mul_assoc,← Complex.ofReal_mul,mul_one_div_cancel
    (by positivity : (2:ℝ)*√3 ≠ 0),Complex.ofReal_one,one_mul]

end Strichartz.Free.Collision
