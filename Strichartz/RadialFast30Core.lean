module

public import Mathlib.Algebra.Order.Field.Rat
import all Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Choose.Basic
import all Mathlib.Data.Nat.Choose.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Rational-only radial kernel evaluator. Its analytic interpretation is proved in RadialFast30Bridge. -/
namespace Strichartz.RadialFast30
structure Interval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace Interval
def point (q : ℚ) : Interval := ⟨q,q⟩

def add (a b : Interval) : Interval := ⟨a.lo+b.lo,a.hi+b.hi⟩

def neg (a : Interval) : Interval := ⟨-a.hi,-a.lo⟩

def sub (a b : Interval) : Interval := add a (neg b)

def mul (a b : Interval) : Interval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def inv (a : Interval) : Interval := ⟨a.hi⁻¹,a.lo⁻¹⟩

def div (a b : Interval) : Interval := mul a (inv b)

def pow (a : Interval) : ℕ → Interval
  | 0 => point 1
  | n+1 => mul (pow a n) a

def pi : Interval := ⟨314159265358979323846/100000000000000000000,
  314159265358979323847/100000000000000000000⟩
def sum (f : ℕ → Interval) : ℕ → Interval
  | 0 => point 0
  | n+1 => add (sum f n) (f n)

def nonnegPow (a : Interval) (n : ℕ) : Interval := ⟨a.lo^n,a.hi^n⟩

end Interval
structure ArcCertificate where
  x : ℚ
  massBound : Interval
  coeff : List Interval
  deriving Repr

namespace ArcCertificate
def read (a : ArcCertificate) (n : ℕ) : Interval := a.coeff.getD n (Interval.point 0)

end ArcCertificate
structure RootBox where
  z : Interval
  root : Interval
  fourth : Interval
  edge : Interval
  deriving Repr

namespace RootBox
def Valid (b : RootBox) : Prop :=
  0≤b.z.lo ∧ b.z.lo≤b.z.hi ∧ b.z.hi≤1 ∧
  0≤b.root.lo ∧ b.root.lo^2≤1-b.z.hi^2 ∧
  0≤b.root.hi ∧ 1-b.z.lo^2≤b.root.hi^2 ∧
  0≤b.fourth.lo ∧ b.fourth.lo^2≤b.root.lo ∧
  0≤b.fourth.hi ∧ b.root.hi≤b.fourth.hi^2 ∧
  0≤b.edge.lo ∧ b.edge.lo^2≤1-b.z.hi^2 ∧
  0≤b.edge.hi ∧ 1-b.z.hi^2≤b.edge.hi^2

instance (b : RootBox) : Decidable b.Valid := by unfold Valid; infer_instance

end RootBox
def binomialQ (n : ℕ) : ℚ := (Nat.fast_choose (2*n) n:ℚ)/4^n
def correctionI (v W Z : Interval) (k : ℚ) (n : ℕ) : Interval :=
  (v.pow 2).add (((((Interval.point (2*k*(-1)^n)).mul v).mul W).mul (Z.nonnegPow n)))

def remainderI (r z k U : ℚ) : Interval :=
  ((Interval.point (U^2*r^38/(361*(1-r^2)))).div (Interval.pi.pow 2)).add
    ((Interval.point (2*k*U*(r*z)^19/(19*(1-r*z)))).div Interval.pi)

def planeV (a : ArcCertificate) (A : ℚ) (n : ℕ) : Interval :=
  (Interval.point (4*A*(1/2)^(n+2))).mul (a.read n)

def lineV (a : ArcCertificate) (A c₃ c₄ : ℚ) (n : ℕ) : Interval :=
  (Interval.point (A*(6*c₃*(2/3)^(n+2)+10*c₄*(2/5)^(n+2)))).mul (a.read n)

def planeFiniteI (a : ArcCertificate) (A k : ℚ) (W Z : Interval) : Interval :=
  Interval.sum (fun n => correctionI (planeV a A n) W Z k (n+2)) 17

def lineFiniteI (a : ArcCertificate) (A c₃ c₄ k : ℚ) (W Z : Interval) : Interval :=
  Interval.sum (fun n => (Interval.point (binomialQ (n+2))).mul
    (correctionI (lineV a A c₃ c₄ n) W Z k (n+2))) 17
def planeBound (a : ArcCertificate) (A k : ℚ) (b : RootBox) : Interval :=
  ((Interval.point (k^2*b.z.hi^4)).add (planeFiniteI a A k b.root b.z)).add
    (remainderI (1/2) b.z.hi k (4*A))

def linePureI (k : ℚ) (b : RootBox) : Interval :=
  (Interval.point (k^2)).mul ((Interval.point 1).sub
    (b.edge.mul (Interval.point (1+b.z.hi^2/2))))

def lineBound (a : ArcCertificate) (A c₃ c₄ k : ℚ) (b : RootBox) : Interval :=
  ((linePureI k b).add (lineFiniteI a A c₃ c₄ k b.fourth b.z)).add
    (remainderI (2/3) b.z.hi k (A*(6*c₃+10*c₄)))

def massI (a : ArcCertificate) (U : ℚ) : Interval := (Interval.point U).mul a.massBound

def amplitudeI (a : ArcCertificate) (U k : ℚ) (W : Interval) : Interval :=
  (massI a U).add ((Interval.point k).mul W)
structure NormCertificate where
  planeA : ℚ
  lineA : ℚ
  lineC₃ : ℚ
  lineC₄ : ℚ
  k : ℚ
  planeBox : RootBox
  lineBox : RootBox
  planeC : ℚ
  lineC : ℚ
  planeN : ℚ
  lineN : ℚ
  planeEWeight : ℚ
  lineEWeight : ℚ
  planeE : ℚ
  lineE : ℚ
  deriving Repr

namespace NormCertificate
def Valid (c : NormCertificate) (a : ArcCertificate) : Prop :=
  0≤c.planeA ∧ 0≤c.lineA ∧ 0≤c.lineC₃ ∧ 0≤c.lineC₄ ∧ 0≤c.k ∧
  c.planeBox.Valid ∧ c.lineBox.Valid ∧
  0≤c.planeC ∧ 0≤c.lineC ∧ 0≤c.planeN ∧ 0≤c.lineN ∧
  c.planeC≤(amplitudeI a (4*c.planeA) c.k c.planeBox.root).lo ∧
  c.lineC≤(amplitudeI a (c.lineA*(6*c.lineC₃+10*c.lineC₄)) c.k c.lineBox.fourth).lo ∧
  (planeBound a c.planeA c.k c.planeBox).hi≤c.planeN^2 ∧
  (lineBound a c.lineA c.lineC₃ c.lineC₄ c.k c.lineBox).hi≤c.lineN^2 ∧
  c.planeE≤(massI a c.planeEWeight).lo ∧ c.lineE≤(massI a c.lineEWeight).lo

instance (c : NormCertificate) (a : ArcCertificate) : Decidable (c.Valid a) := by
  unfold Valid; infer_instance

end NormCertificate
end Strichartz.RadialFast30
