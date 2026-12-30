module

public import Strichartz.PolarizedFields
import all Strichartz.PolarizedFields
public import Strichartz.ProductContinuity
import all Strichartz.ProductContinuity
public import Strichartz.SpaceFields
import all Strichartz.SpaceFields

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Projection formulas and regularity of the oscillator moments -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free
open Lens ProductL2

def fourthField (p q : PlaneH) (z : ℝ × Plane) :=
  Space.plane (planeOsc p z.1) z.2 * ‖planeOsc q z.1 z.2‖^2

def PlaneProjection (S : Set PlaneH) : Prop :=
  ∀ p q : PlaneH, Integrable (fourthField p q) (angle.prod volume) ∧
    (∫ z, fourthField p q z ∂angle.prod volume) = ‖pairProj S p q‖^2

def sixthField (v w r : LineH) (z : ℝ × ℝ) : ℝ :=
  π * √3 * ‖lineOsc v z.1 z.2‖^2 * ‖lineOsc w z.1 z.2‖^2 * ‖lineOsc r z.1 z.2‖^2

def LineProjection (S : Set LineH) : Prop :=
  ∀ v w r : LineH, Integrable (sixthField v w r) (angle.prod volume) ∧
    (∫ z, sixthField v w r z ∂angle.prod volume) = ‖threeProj S v w r‖^2

theorem continuous_pairProj (P : Set PlaneH) :
    Continuous (fun pq : PlaneH × PlaneH => pairProj P pq.1 pq.2) :=
  (projectOn (pairSet P)).continuous.comp (continuous_tensor _ _)

theorem continuous_threeProj (S : Set LineH) :
    Continuous (fun pqr : LineH × LineH × LineH => threeProj S pqr.1 pqr.2.1 pqr.2.2) := by
  have h : Continuous (fun pqr : LineH × LineH × LineH => three pqr.1 pqr.2.1 pqr.2.2) :=
    (continuous_tensor _ _).comp (continuous_fst.prodMk
      ((continuous_tensor _ _).comp continuous_snd))
  exact (projectOn ((fun u => three u u u) '' S)).continuous.comp h

theorem measurable_pairOsc (p q : PlaneH) : Measurable (pairOsc p q) :=
  (measurable_const.mul (planeOsc_measurable p)).mul (planeOsc_measurable q)

theorem measurable_tripleOsc (p q r : LineH) : Measurable (tripleOsc p q r) :=
  ((measurable_const.mul (lineOsc_measurable p)).mul (lineOsc_measurable q)).mul
    (lineOsc_measurable r)

theorem pairOsc_sq (p q : PlaneH) :
    (fun z => ‖pairOsc p q z‖^2) = fourthField p q := by
  funext z
  simp only [pairOsc,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (show 0 ≤ 2*π by positivity),fourthField,Strichartz.Space.plane]

theorem tripleOsc_sq (p q r : LineH) :
    (fun z => ‖tripleOsc p q r z‖^2) = sixthField p q r := by
  funext z
  simp only [tripleOsc,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (show 0 ≤ π*√3 by positivity),sixthField]

end Strichartz.Free
