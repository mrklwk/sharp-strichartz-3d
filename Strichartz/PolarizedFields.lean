module

public import Strichartz.FactorFlowSlices
import all Strichartz.FactorFlowSlices
public import Strichartz.PairProjection
import all Strichartz.PairProjection
public import Strichartz.PolarDefs
import all Strichartz.PolarDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Polarized oscillator moments on test sets -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free
open ProductL2 Lens

abbrev TripleH := Lp ℂ 2 ((volume : Measure ℝ).prod
  ((volume : Measure ℝ).prod (volume : Measure ℝ)))

def three (v w r : LineH) : TripleH := tensor v (tensor w r)

def threeProj (S : Set LineH) (v w r : LineH) : TripleH :=
  projectOn ((fun u => three u u u) '' S) (three v w r)

def pairOsc (p q : PlaneH) (z : ℝ × Plane) : ℂ :=
  (↑(√(2*π)):ℂ) * planeOsc p z.1 z.2 * planeOsc q z.1 z.2
def tripleOsc (p q r : LineH) (z : ℝ × ℝ) : ℂ :=
  (↑(√(π*√3)):ℂ) * lineOsc p z.1 z.2 * lineOsc q z.1 z.2 * lineOsc r z.1 z.2

def PolarizedPlane (D P : Set PlaneH) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, ∀ r ∈ D, ∀ s ∈ D,
    Integrable (fun z => star (pairOsc p q z) * pairOsc r s z) (angle.prod volume) ∧
    (∫ z, star (pairOsc p q z) * pairOsc r s z ∂angle.prod volume) =
      ⟪pairProj P p q,pairProj P r s⟫_ℂ

def PolarizedLine (D S : Set LineH) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, ∀ r ∈ D, ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
    Integrable (fun z => star (tripleOsc p q r z) * tripleOsc a b c z) (angle.prod volume) ∧
    (∫ z, star (tripleOsc p q r z) * tripleOsc a b c z ∂angle.prod volume) =
      ⟪threeProj S p q r,threeProj S a b c⟫_ℂ

end Strichartz.Free
