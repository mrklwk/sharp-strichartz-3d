module

public import Strichartz.OscFlowDefs
import all Strichartz.OscFlowDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Gaussian weight and the weighted pairing in a single spatial coordinate. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Line.Fock Line.Fock.Basis

def attenuation (a c : ℂ) (t s : ℝ) :=
  Real.exp (-(93/100)*(nu a t)^2*(s-center a c t)^2)

def axisPair {a : ℂ} (ha : 0 < a.re) (c : ℂ) (t : ℝ) (x u : ℂ) (s : ℝ) : ℂ :=
  (attenuation a c t s:ℂ) * (conj (lineFlow t (shift ha c x) s) * lineFlow t (shift ha c u) s)

end Strichartz.Free.Gauss.Signed.Coordinates
