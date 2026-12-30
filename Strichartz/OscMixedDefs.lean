module

public import Strichartz.OscFlowDefs
import all Strichartz.OscFlowDefs
public import Strichartz.OscTimeMass
import all Strichartz.OscTimeMass
public import Strichartz.SignPlaneKernel
import all Strichartz.SignPlaneKernel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Gaussian weight and the weighted pairing in a single spatial coordinate. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates.Mixed
open Line.Fock Line.Fock.Basis

def attenuation (a c : ℂ) (t s : ℝ) :=
  Real.exp (-(107/200)*(nu a t)^2*(s-Basis.center a c t)^2)

def axisPair {a : ℂ} (ha : 0 < a.re) (c : ℂ) (t : ℝ) (x u : ℂ) (s : ℝ) : ℂ :=
  (attenuation a c t s:ℂ) * (conj (lineFlow t (shift ha c x) s) * lineFlow t (shift ha c u) s)

def axis (a : ℂ) (t : ℝ) (x u : ℂ) : ℂ :=
  (1-(Projection.Schur.q:ℂ))*conj x*u - (Projection.Schur.q:ℂ)/2 *
    (OscTime.ρ a t*u^2 + conj (OscTime.ρ a t)*(conj x)^2)

end Strichartz.Free.Gauss.Signed.Coordinates.Mixed
