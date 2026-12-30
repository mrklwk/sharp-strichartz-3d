module

public import Strichartz.FactorFlowCoords
import all Strichartz.FactorFlowCoords
public import Strichartz.ProductL2
import all Strichartz.ProductL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import all Mathlib.Analysis.InnerProductSpace.Projection.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Closed span projections and planar pairs -/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace
namespace Strichartz.Free
open ProductL2
variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

def projectOn (S : Set J) := (span ℂ S).topologicalClosure.starProjection

abbrev PairH := Lp ℂ 2 ((volume : Measure Plane₂).prod (volume : Measure Plane₂))
def pairSet (S : Set PlaneH) : Set PairH := (fun v => tensor v v) '' S
def pairProj (S : Set PlaneH) (p q : PlaneH) := projectOn (pairSet S) (tensor p q)

end Strichartz.Free
