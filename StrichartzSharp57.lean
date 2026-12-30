module

public import Strichartz.SharpFromTwoRows41
import all Strichartz.SharpFromTwoRows41
public import Strichartz.Finite42TinyRow00
import all Strichartz.Finite42TinyRow00
public import Strichartz.Finite42TinyRow10
import all Strichartz.Finite42TinyRow10
public import Strichartz.Finite42MiddleRow10
import all Strichartz.Finite42MiddleRow10
public import Strichartz.Finite57MiddleRow0
import all Strichartz.Finite57MiddleRow0

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory
namespace Strichartz.Free
theorem sharp_constant57 :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_from_two_rows41 Stability.Hermite.Finite42.tiny_row00
    Strichartz.Med.Finite57.Row0.matrices Stability.Hermite.Finite42.tiny_row10
    Strichartz.Med.Finite38.Row10.matrices

theorem sharp_estimate57
    {f : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (hs : ∀ᵐ t ∂volume,(fun x => u (t,x))=ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate_from_two_rows41 Stability.Hermite.Finite42.tiny_row00
    Strichartz.Med.Finite57.Row0.matrices Stability.Hermite.Finite42.tiny_row10
    Strichartz.Med.Finite38.Row10.matrices hu hs

theorem sharp57 (f : H) :
    eLpNorm (rep f) q volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate57 (version f).1
    (Filter.Eventually.of_forall (version f).2)

theorem gaussian_attains57 :
    ‖gaussian‖ = 1 ∧ eLpNorm (rep gaussian) q volume = best := by
  refine ⟨gaussian_profile.unit,?_⟩
  rw [gaussian_norm,sharp_constant57]
  rfl
end Strichartz.Free
