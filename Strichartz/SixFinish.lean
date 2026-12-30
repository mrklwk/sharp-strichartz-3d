module

public import Strichartz.SixContinuous
import all Strichartz.SixContinuous
public import Strichartz.SixAction
import all Strichartz.SixAction

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The six-copy step, with no assumptions concerning the Gaussian
integrals or the conditional expectation operator. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Stability
open Gauss

theorem six_copy : SixCopy := Six.six_of_limits Six.limits

theorem six_ratio {g : PlaneH} (hg : ‖g‖ = 1) (hd : D g < 29/200) :
    0 < Six.C g 5 ∧ 1-960/209*D g ≤ Six.C g 6/Six.C g 5 := by
  obtain ⟨h₅,h₆⟩ := (Six.compression Six.limits hg).lower hd
  exact ⟨h₅,(le_div_iff₀ h₅).mpr (by rwa [mul_comm])⟩

theorem six_overlap {g : PlaneH} (hg : ‖g‖ = 1) (hd : D g < 29/200) :
    ∃ (a : ℂ) (G : PlaneH), Width a G ∧ below g (overlap g G) ∧
      75/128*(1-960/209*D g) ≤ ‖⟪g,G⟫_ℂ‖^2 ∧ 5235/26752 < ‖⟪g,G⟫_ℂ‖^2 := by
  obtain ⟨a,G,hG,hm⟩ := attained g hg
  obtain ⟨C,hc,α,hα,ν,U,B,hf⟩ := six_copy g _ hg hd hm
  refine ⟨a,G,hG,hm,?_,overlap_bound hc hd hf.upper⟩
  obtain ⟨h₅,h₆⟩ := hc.lower hd
  apply le_of_mul_le_mul_right _ h₅
  change _ ≤ overlap g G * C 5
  linarith only [hf.upper,h₆]

end Strichartz.Free.Stability
