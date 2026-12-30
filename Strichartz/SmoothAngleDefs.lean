module

public import Strichartz.SmoothAngleLens
import all Strichartz.SmoothAngleLens
public import Strichartz.LinearVersion
import all Strichartz.LinearVersion

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The unnormalized maximum on oscillator spacetime -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens

def oscMeasure : Measure (ℝ × Lens.Space) := angle.prod (volume.prod volume)
def oscValue (F : H) := Space.gaussDen * (mass volume (U F) / constant)

theorem den_pos : 0 < Space.gaussDen := by unfold Space.gaussDen; positivity

theorem osc_mass (F : H) :
    mass oscMeasure (compactify U F) = Space.gaussDen * mass normalized (compactify U F) := by
  have hp := den_pos
  unfold mass
  rw [normalized,Space.spacetime,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  rfl

theorem osc_ae {p : ℝ × Lens.Space → Prop} (h : ∀ᵐ z ∂normalized, p z) :
    ∀ᵐ z ∂oscMeasure, p z := by
  have hn : ENNReal.ofReal Space.gaussDen⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr den_pos)).ne'
  simpa only [oscMeasure,normalized,Space.spacetime,Measure.ae_ennreal_smul_measure_iff hn] using h

end Strichartz.Free
