module

public import Strichartz.RadialAssembly30Trim
import all Strichartz.RadialAssembly30Trim

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! One physical cutoff, two complementary Gaussian angles, and the
common-width parameters used in the finite radial table. -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.Stability.SixProbe.RadialWitness

def ratioWidth (s x : ℝ) := s*((1+x)/(1-x))^2
def geometricCutoff (s x : ℝ) := (1-x)/(2*s*(1+x))
def tableAngle (x : ℝ) := π/2+2*arctan x
def testWidth (s x z : ℝ) := ratioWidth s x*(1-z*x)/(1+z*x)
def lineParameter (x z : ℝ) := x*(2-z-z*x^2)/(1+(1-2*z)*x^2)

theorem ratioWidth_pos {s x : ℝ} (hs : 0<s) (hx : 0≤x) (hx1 : x<1) : 0<ratioWidth s x := by
  have hm : 0<1-x := sub_pos.mpr hx1
  unfold ratioWidth
  positivity

theorem geometricCutoff_nonneg {s x : ℝ} (hs : 0<s) (hx : 0≤x) (hx1 : x<1) :
    0≤geometricCutoff s x := by
  have hm : 0<1-x := sub_pos.mpr hx1
  unfold geometricCutoff
  positivity

theorem tableAngle_nonneg {x : ℝ} (hx : 0≤x) : 0≤tableAngle x := by
  unfold tableAngle
  exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (arctan_nonneg.mpr hx))

theorem tableAngle_lt_pi {x : ℝ} (hx1 : x<1) : tableAngle x<π := by
  have h := arctan_strictMono hx1
  rw [arctan_one] at h
  unfold tableAngle
  linarith

theorem arctan_ratio {x : ℝ} (hx1 : x<1) :
    arctan ((1+x)/(1-x))=π/4+arctan x := by
  have h := arctan_add (x:=(1:ℝ)) (y:=x) (by simpa using hx1)
  simpa only [one_mul,arctan_one] using h.symm

theorem cutoffAngle_plane {s x : ℝ} (hs : 0<s) (hx : 0≤x) (hx1 : x<1) :
    cutoffAngle (ratioWidth s x) (geometricCutoff s x)=tableAngle x := by
  have hm : 1-x≠0 := by linarith
  have hp : 1+x≠0 := by positivity
  have he : 2*ratioWidth s x*geometricCutoff s x=(1+x)/(1-x) := by
    unfold ratioWidth geometricCutoff
    field_simp
    <;> ring
  rw [cutoffAngle,he,arctan_ratio hx1]
  unfold tableAngle
  ring

theorem cutoffAngle_line {s x : ℝ} (hs : 0<s) (hx : 0≤x) (hx1 : x<1) :
    cutoffAngle s (geometricCutoff s x)=π-tableAngle x := by
  have hp : 1+x≠0 := by positivity
  have hm : 0<1-x := sub_pos.mpr hx1
  have he : 2*s*geometricCutoff s x=((1+x)/(1-x))⁻¹ := by
    unfold geometricCutoff
    field_simp
  rw [cutoffAngle,he,arctan_inv_of_pos (by positivity : 0<(1+x)/(1-x)),arctan_ratio hx1]
  unfold tableAngle
  ring

theorem tableAngle_mono : Monotone tableAngle := by
  intro x y hxy
  unfold tableAngle
  linarith [arctan_le_arctan_iff.mpr hxy]

theorem box_arcs {s x x₀ : ℝ} (hs : 0<s) (hx : 0≤x) (hx1 : x<1) (h₀ : x₀≤x) :
    physicalArc (ratioWidth s x) (tableAngle x₀)⊆
      Ioc (-geometricCutoff s x) (geometricCutoff s x) ∧
    Ioc (-geometricCutoff s x) (geometricCutoff s x)⊆
      physicalArc s (π-tableAngle x₀) := by
  have hm := tableAngle_mono h₀
  constructor
  · rw [←physicalArc_cutoff (ratioWidth_pos hs hx hx1),cutoffAngle_plane hs hx hx1]
    exact Decomposition.physicalArc_mono hm
  · rw [←physicalArc_cutoff hs,cutoffAngle_line hs hx hx1]
    exact Decomposition.physicalArc_mono (by linarith)

end Strichartz.Free.Stability.SixProbe.RadialWitness
