module

public import Strichartz.SmoothAngleDefs
import all Strichartz.SmoothAngleDefs
public import Strichartz.SmoothSequence
import all Strichartz.SmoothSequence
public import Strichartz.FactorFlowLens
import all Strichartz.FactorFlowLens
public import Strichartz.SmoothPlaneEquiv
import all Strichartz.SmoothPlaneEquiv

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Oscillator images of regularized product directions -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Smooth
open Lens Variational

theorem direction_factor (n : ℕ) (g : PlaneH) (v : LineH) :
    compactify U (A n (separatedInput g v)) =ᵐ[oscMeasure]
      fun z => planeOsc (approx Plane₂ n g) z.1 z.2.1 * lineOsc (approx ℝ n v) z.1 z.2.2 := by
  rw [A,approx_factor]
  exact osc_ae (compactify_factor _ _)

theorem direction_plane (n : ℕ) (g : PlaneH) :
    Measurable (fun z : ℝ × Lens.Space => planeOsc (approx Plane₂ n g) z.1 z.2.1) :=
  (planeOsc_measurable _).comp (measurable_fst.prodMk measurable_snd.fst)

theorem direction_line (n : ℕ) (v : LineH) :
    Measurable (fun z : ℝ × Lens.Space => lineOsc (approx ℝ n v) z.1 z.2.2) :=
  (lineOsc_measurable _).comp (measurable_fst.prodMk measurable_snd.snd)

end Strichartz.Free.Smooth
