module

public import Strichartz.RadialAssembly30Sum
import all Strichartz.RadialAssembly30Sum
public import Strichartz.RadialInterval30Roots
import all Strichartz.RadialInterval30Roots

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30

structure RationalTimeRow where
  third : Bool
  a : ℚ
  β : ℚ
  j : ℚ
  p : ℚ
  q₀ : ℚ
  q₁ : ℚ
  deriving Repr

namespace RationalTimeRow
noncomputable def real (r : RationalTimeRow) : TwoArcs.TimeRow :=
  ⟨if r.third then Center.Coefficients.thirdRow else Center.Coefficients.secondRow,
    r.a,r.β,r.j,r.p,r.q₀,r.q₁⟩
def coefficients (r : RationalTimeRow) : Fin 5 → ℚ := if r.third then
  ![31/20,15551/10000,250/10000,7850/10000,7554/10000] else
  ![7/4,17421/10000,222/10000,7020/10000,10641/10000]

theorem real_valid (r : RationalTimeRow) : r.real.coefficients.Valid := by
  cases h : r.third
  · simpa [real,h] using Center.Coefficients.secondRow_valid
  · simpa [real,h] using Center.Coefficients.thirdRow_valid
end RationalTimeRow

structure TimeCertificate where
  row : RationalTimeRow
  lower : ℚ
  upper : ℚ
  midpointRoot : Interval
  line : ChordBox
  plane : ChordBox
  overlap : SumBox
  k : ℚ
  EL : ℚ
  EP : ℚ
  mode : Fin 4
  cache : Fin 24 → Interval

namespace TimeCertificate
variable (c : TimeCertificate)
def midpoint : ℚ := (c.lower+c.upper)/2
def halfWidth : ℚ := (c.upper-c.lower)/2
def rootSlope : Interval := (Interval.point (2*c.midpoint)).div
  ((Interval.point 3).mul (c.midpointRoot.pow 2))
def computedAtoms : Fin 24 → Interval :=
  ![Interval.point c.row.a,Interval.point c.row.β,Interval.point c.row.j,
    Interval.point c.row.p,Interval.point (c.row.p⁻¹^2),Interval.point c.row.q₁,
    Interval.point (c.row.q₀⁻¹^2),
    Interval.point (c.row.coefficients 0),Interval.point (c.row.coefficients 1),
    Interval.point (c.row.coefficients 2),Interval.point (c.row.coefficients 3),
    Interval.point (c.row.coefficients 4),c.midpointRoot,c.rootSlope,
    Interval.point c.midpoint,Interval.point c.halfWidth,Interval.point c.k,
    c.overlap.bound,c.line.intercept,c.plane.intercept,c.line.gradient,c.plane.gradient,
    Interval.point c.EL,Interval.point c.EP]

def atoms : Fin 24 → Interval := c.cache

def Numeric : Prop :=
  0≤c.lower ∧ c.lower<c.upper ∧ c.upper≤281/500 ∧
  c.row.a<1 ∧ 0≤c.row.β ∧ c.row.j≤1 ∧ 0<c.row.p ∧ 0<c.row.q₀ ∧ c.row.q₀≤c.row.q₁ ∧
  c.line.l=0 ∧ c.line.h=156/1000 ∧
  c.plane.l=1-639/1000*(1+c.upper^2) ∧ c.plane.h=(29/200)/(439/1000) ∧
  c.overlap.time=c.upper ∧ 0≤c.k ∧
  0<c.midpointRoot.lo ∧ c.midpointRoot.lo^3≤1+c.midpoint^2 ∧
  0≤c.midpointRoot.hi ∧ 1+c.midpoint^2≤c.midpointRoot.hi^3 ∧
  0<((Interval.point 3).mul (c.midpointRoot.pow 2)).lo

instance : Decidable c.Numeric := by unfold Numeric; infer_instance

def coreCheck : Bool := decide c.Numeric && c.line.check && c.plane.check && c.overlap.check &&
  TimeExpr.radius.check c.atoms && TimeExpr.H.check c.atoms &&
  TimeExpr.check c.atoms c.mode false && TimeExpr.check c.atoms c.mode true

def check : Bool := decide (c.cache=c.computedAtoms) && c.coreCheck

theorem cache_eq (hc : c.check=true) : c.cache=c.computedAtoms := by
  have hh : c.cache=c.computedAtoms ∧ c.coreCheck=true := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using hc
  exact hh.1


theorem checks (hc : c.check=true) :
    c.Numeric ∧ c.line.check=true ∧ c.plane.check=true ∧ c.overlap.check=true ∧
    TimeExpr.radius.check c.atoms=true ∧ TimeExpr.H.check c.atoms=true ∧
    TimeExpr.check c.atoms c.mode false=true ∧ TimeExpr.check c.atoms c.mode true=true := by
  have hh : c.cache=c.computedAtoms ∧ c.coreCheck=true := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using hc
  simpa only [coreCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hh.2

end TimeCertificate
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
