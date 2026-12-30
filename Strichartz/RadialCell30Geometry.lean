module

public import Strichartz.RadialNorm30Fields
import all Strichartz.RadialNorm30Fields
public import Strichartz.RadialAssembly30TimeCertificate
import all Strichartz.RadialAssembly30TimeCertificate
public import Strichartz.RadialAssembly30Monotone
import all Strichartz.RadialAssembly30Monotone
public import Strichartz.RadialScalar30Tangents
import all Strichartz.RadialScalar30Tangents

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Rational identification of the norm and time certificates with one
physical width rectangle. -/
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
open RadialWitness

def lineParameterQ (x z : ℚ) : ℚ := x*(2-z-z*x^2)/(1+(1-2*z)*x^2)

theorem lineParameterQ_cast (x z : ℚ) :
    (lineParameterQ x z:ℝ)=lineParameter (x:ℝ) (z:ℝ) := by
  simp only [lineParameterQ,lineParameter,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,
    Rat.cast_add,Rat.cast_ofNat,Rat.cast_one,Rat.cast_pow]

structure CellGeometry where
  upper : ℚ
  z : ℚ
  ηL : ℚ
  ηP : ℚ
  deriving Repr

namespace CellGeometry
variable (g : CellGeometry) (n : NormCertificate) (a : ArcCertificate) (t : TimeCertificate)

def planeWeight : ℚ := (112867/300000)*2*(t.row.coefficients 1)*(t.row.q₁-t.row.q₀)
def lineWeight : ℚ := (112867/300000)*(t.row.q₀⁻¹^2-t.row.q₁⁻¹^2)
def lineThird : ℚ := t.row.coefficients 3
def lineFourth : ℚ := t.row.coefficients 4*(805/1000)

def Range : Prop :=
  0≤a.x ∧ a.x≤g.upper ∧ g.upper≤1 ∧ 0≤g.z ∧ g.z<1 ∧ 0≤g.ηL ∧ 0≤g.ηP ∧
  n.planeBox.z.lo≤g.z*a.x ∧ g.z*g.upper≤n.planeBox.z.hi ∧
  n.lineBox.z.lo≤lineParameterQ a.x g.z ∧ lineParameterQ g.upper g.z≤n.lineBox.z.hi

def Matches : Prop :=
  n.planeA=planeWeight t*g.ηP^3 ∧ n.lineA=lineWeight t ∧
  n.lineC₃=lineThird t*g.ηL^5 ∧ n.lineC₄=lineFourth t*g.ηL^9 ∧
  n.planeEWeight=-3*planeWeight t*g.ηP^4 ∧
  n.lineEWeight=-lineWeight t*(5*lineThird t*g.ηL^6+9*lineFourth t*g.ηL^10) ∧
  t.line.C=n.lineC ∧ t.line.N=n.lineN ∧ t.plane.C=n.planeC ∧ t.plane.N=n.planeN ∧
  t.k=n.k ∧ t.EL=n.lineE ∧ t.EP=n.planeE

instance : Decidable (g.Range n a) := by unfold Range; infer_instance
instance : Decidable (g.Matches n t) := by unfold Matches; infer_instance

theorem plane_mem (hg : g.Range n a) {x : ℝ} (hx : (a.x:ℝ)≤x) (hx' : x≤(g.upper:ℝ)) :
    n.planeBox.z.Contains ((g.z:ℝ)*x) := by
  obtain ⟨_,_,_,hz,_,_,_,hl,hu,_,_⟩ := hg
  have hz' : (0:ℝ)≤g.z := by exact_mod_cast hz
  have hh := planeParameter_box hx hx' hz'
  have hl' : (n.planeBox.z.lo:ℝ)≤(g.z:ℝ)*(a.x:ℝ) := by exact_mod_cast hl
  have hu' : (g.z:ℝ)*(g.upper:ℝ)≤(n.planeBox.z.hi:ℝ) := by exact_mod_cast hu
  exact ⟨hl'.trans hh.1,hh.2.trans hu'⟩

theorem line_mem (hg : g.Range n a) {x : ℝ} (hx : (a.x:ℝ)≤x) (hx' : x≤(g.upper:ℝ)) :
    n.lineBox.z.Contains (lineParameter x (g.z:ℝ)) := by
  obtain ⟨h₀,_,h₁,hz,hz1,_,_,_,_,hl,hu⟩ := hg
  have hh := lineParameter_box (z:=(g.z:ℝ)) (by exact_mod_cast h₀) (by exact_mod_cast h₁) hx hx'
    (by exact_mod_cast hz) (by exact_mod_cast hz1)
  have hl' : (n.lineBox.z.lo:ℝ)≤lineParameter (a.x:ℝ) (g.z:ℝ) := by
    rw [←lineParameterQ_cast]
    exact_mod_cast hl
  have hu' : lineParameter (g.upper:ℝ) (g.z:ℝ)≤(n.lineBox.z.hi:ℝ) := by
    rw [←lineParameterQ_cast]
    exact_mod_cast hu
  exact ⟨hl'.trans hh.1,hh.2.trans hu'⟩

end CellGeometry
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
