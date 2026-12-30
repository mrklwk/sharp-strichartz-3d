module

public import Strichartz.RadialAssembly30Geometry
import all Strichartz.RadialAssembly30Geometry

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact algebraic parameters for the shared-width Gaussian tests. -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.Stability.SixProbe.RadialWitness

theorem ordered_width_parameter {r s : ℝ} (hs : 0<s) (hrs : s≤r) :
    ∃ x : ℝ,0≤x ∧ x<1 ∧ r=ratioWidth s x := by
  have hr : 0<r := hs.trans_le hrs
  have hs' : 0<√s := sqrt_pos.mpr hs
  have hr' : 0<√r := sqrt_pos.mpr hr
  let x := (√r-√s)/(√r+√s)
  have hx : 0≤x := div_nonneg (sub_nonneg.mpr (sqrt_le_sqrt hrs)) (by positivity)
  have hx1 : x<1 := by
    apply (div_lt_one (by positivity : 0<√r+√s)).mpr
    linarith
  refine ⟨x,hx,hx1,?_⟩
  have hn : √r+√s≠0 := by positivity
  have hs0 : √s≠0 := hs'.ne'
  have he : (1+x)/(1-x)=√r/√s := by
    dsimp only [x]
    field_simp [hs0,hn]
    <;> ring
  rw [ratioWidth,he,div_pow,sq_sqrt hs.le,sq_sqrt hr.le]
  field_simp

theorem testWidth_pos {s x z : ℝ} (hs : 0<s) (hx : 0≤x) (hx1 : x<1)
    (hz : 0≤z) (hz1 : z≤1) : 0<testWidth s x z := by
  have hzx : z*x<1 := (mul_le_mul_of_nonneg_right hz1 hx).trans_lt (by simpa using hx1)
  have hm : 0<1-z*x := sub_pos.mpr hzx
  have hp : 0<1+z*x := by positivity
  exact div_pos (mul_pos (ratioWidth_pos hs hx hx1) hm) hp

theorem targetParameter_plane {s x z : ℝ} (hs : 0<s) (hx : 0≤x) (hx1 : x<1)
    (hz : 0≤z) (hz1 : z≤1) :
    targetParameter (ratioWidth s x) (testWidth s x z)=-z*x := by
  have hr := ratioWidth_pos hs hx hx1
  have hb := testWidth_pos hs hx hx1 hz hz1
  have hp : 1+z*x≠0 := by positivity
  apply (div_eq_iff (add_pos hb hr).ne').mpr
  unfold testWidth
  field_simp
  <;> ring

theorem lineParameter_denominator {x z : ℝ} (hx : 0≤x) (hx1 : x<1) (hz1 : z≤1) :
    0<1+(1-2*z)*x^2 := by
  have hx2 : x^2<1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sq_nonneg x)]

theorem targetParameter_line {s x z : ℝ} (hs : 0<s) (hx : 0≤x) (hx1 : x<1)
    (hz : 0≤z) (hz1 : z≤1) :
    targetParameter s (testWidth s x z)=lineParameter x z := by
  have hb := testWidth_pos hs hx hx1 hz hz1
  have hp : 1+z*x≠0 := by positivity
  have hm : 1-x≠0 := by linarith
  have hd := lineParameter_denominator hx hx1 hz1
  apply (div_eq_div_iff (add_pos hb hs).ne' hd.ne').mpr
  unfold testWidth ratioWidth
  field_simp
  <;> ring

theorem plane_parameter_range {x z : ℝ} (hx : 0≤x) (hx1 : x<1)
    (hz : 0≤z) (hz1 : z≤1) : 0≤z*x ∧ z*x<1 := by
  exact ⟨mul_nonneg hz hx,(mul_le_mul_of_nonneg_right hz1 hx).trans_lt (by simpa using hx1)⟩

theorem line_parameter_range {x z : ℝ} (hx : 0≤x) (hx1 : x<1)
    (hz : 0≤z) (hz1 : z≤1) : 0≤lineParameter x z ∧ lineParameter x z<1 := by
  have hd := lineParameter_denominator hx hx1 hz1
  have hx2 : x^2≤1 := by nlinarith
  have hn : 0≤2-z-z*x^2 := by
    have hh := mul_le_mul_of_nonneg_left hx2 hz
    linarith
  constructor
  · exact div_nonneg (mul_nonneg hx hn) hd.le
  · have hh := targetParameter_range (r:=1) (b:=testWidth 1 x z) (by norm_num) (testWidth_pos (s:=1) (by norm_num) hx hx1 hz hz1)
    rw [targetParameter_line (s:=1) (by norm_num) hx hx1 hz hz1] at hh
    exact (abs_lt.mp hh).2

end Strichartz.Free.Stability.SixProbe.RadialWitness
