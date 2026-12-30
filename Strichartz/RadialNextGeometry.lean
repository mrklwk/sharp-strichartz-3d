module

public import Strichartz.ArcRemaining
import all Strichartz.ArcRemaining

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact common-width geometry for the two radial time tests.
These algebraic statements concern every point in the parameter rectangle;
no endpoint sampling is used. -/
noncomputable section
namespace Strichartz.ArcBounds.CommonWidth
open Real
set_option maxHeartbeats 800000

def diskAdd (s x : ℝ) := (s+x)/(1+s*x)
def width (s : ℝ) := (1+s)/(1-s)
def planeRadius (s z : ℝ) := z*s
def commonRadius (s z : ℝ) := s*(1-z)/(1-z*s^2)
def lineRadius (s z : ℝ) := s*(2-z-z*s^2)/(1+(1-2*z)*s^2)

theorem common_den_pos {s z : ℝ} (hs : 0≤s) (hs' : s<1) (hz : 0≤z) (hz' : z≤1) :
    0<1-z*s^2 := by
  have hsq : s^2<1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hz') (sq_nonneg s)]

theorem line_den_pos {s z : ℝ} (hs : 0≤s) (hs' : s<1) (hz : 0≤z) (hz' : z≤1) :
    0<1+(1-2*z)*s^2 := by
  have hsq : s^2<1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hz') (sq_nonneg s)]

theorem plane_range {s z : ℝ} (hs : 0≤s) (hs' : s<1) (hz : 0≤z) (hz' : z≤1) :
    0≤planeRadius s z ∧ planeRadius s z<1 := by
  dsimp only [planeRadius]
  constructor
  · positivity
  · exact lt_of_le_of_lt (by nlinarith [mul_nonneg (sub_nonneg.mpr hz') hs]) hs'

theorem common_range {s z : ℝ} (hs : 0≤s) (hs' : s<1) (hz : 0≤z) (hz' : z≤1) :
    0≤commonRadius s z ∧ commonRadius s z<1 := by
  have hd := common_den_pos hs hs' hz hz'
  constructor
  · exact div_nonneg (mul_nonneg hs (sub_nonneg.mpr hz')) hd.le
  · rw [commonRadius,div_lt_one hd]
    have hh : 0<(1-s)*(1+z*s) := mul_pos (sub_pos.mpr hs') (by positivity)
    nlinarith only [hh]

theorem common_as_diskAdd {s z : ℝ} :
    commonRadius s z=diskAdd s (-(planeRadius s z)) := by
  unfold commonRadius diskAdd planeRadius
  congr 1 <;> ring

theorem line_as_diskAdd {s z : ℝ} (hs : 0≤s) (hs' : s<1) (hz : 0≤z) (hz' : z≤1) :
    lineRadius s z=diskAdd s (commonRadius s z) := by
  have hd := (common_den_pos hs hs' hz hz').ne'
  have hl := (line_den_pos hs hs' hz hz').ne'
  have hc := (common_range hs hs' hz hz').1
  have hm : 1+s*commonRadius s z≠0 := by positivity
  unfold lineRadius diskAdd
  apply (div_eq_div_iff hl hm).mpr
  unfold commonRadius
  apply (mul_left_cancel₀ hd)
  field_simp [hd]
  ring

theorem diskAdd_range {s x : ℝ} (hs : 0≤s) (hs' : s<1) (hx : 0≤x) (hx' : x<1) :
    0≤diskAdd s x ∧ diskAdd s x<1 := by
  have hd : 0<1+s*x := by positivity
  constructor
  · exact div_nonneg (add_nonneg hs hx) hd.le
  · rw [diskAdd,div_lt_one hd]
    have h := mul_pos (sub_pos.mpr hs') (sub_pos.mpr hx')
    nlinarith only [h]

theorem line_range {s z : ℝ} (hs : 0≤s) (hs' : s<1) (hz : 0≤z) (hz' : z≤1) :
    0≤lineRadius s z ∧ lineRadius s z<1 := by
  rw [line_as_diskAdd hs hs' hz hz']
  exact diskAdd_range hs hs' (common_range hs hs' hz hz').1 (common_range hs hs' hz hz').2

theorem common_point {s z : ℝ} (hs : 0≤s) (hs' : s<1) (hz : 0≤z) (hz' : z≤1) :
    diskAdd s (-(planeRadius s z)) = -diskAdd s (-(lineRadius s z)) := by
  rw [← common_as_diskAdd,line_as_diskAdd hs hs' hz hz']
  have hc := common_range hs hs' hz hz'
  have hn : 1+s*commonRadius s z≠0 := ne_of_gt (by nlinarith [mul_nonneg hs hc.1])
  have hd := diskAdd_range hs hs' hc.1 hc.2
  have hh : 1-s*diskAdd s (commonRadius s z)≠0 := by
    have hp : s*diskAdd s (commonRadius s z)<1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right hs hd.2.le) hs'
    linarith
  conv_rhs => unfold diskAdd
  simp only [← sub_eq_add_neg,mul_neg]
  change commonRadius s z = -((s-diskAdd s (commonRadius s z))/(1-s*diskAdd s (commonRadius s z)))
  rw [← neg_div,eq_div_iff hh]
  unfold diskAdd
  apply (mul_left_cancel₀ hn)
  field_simp [hn]
  ring

theorem width_pos {s : ℝ} (hs : -1<s) (hs' : s<1) : 0<width s :=
  div_pos (by linarith) (sub_pos.mpr hs')

theorem width_diskAdd {s x : ℝ} (hs : -1<s) (hs' : s<1) (hx : -1<x) (hx' : x<1) :
    width (diskAdd s x)=width s*width x := by
  have hden : 1+s*x≠0 := by
    have h1 := mul_pos (by linarith : 0<1+s) (by linarith : 0<1+x)
    have h2 := mul_pos (by linarith : 0<1-s) (by linarith : 0<1-x)
    nlinarith
  have hout : 1+s*x-(s+x)≠0 := by
    have h := mul_pos (sub_pos.mpr hs') (sub_pos.mpr hx')
    nlinarith
  have hsne : 1-s≠0 := by linarith
  have hxne : 1-x≠0 := by linarith
  unfold width diskAdd
  field_simp [hden,hsne,hxne,hout]
  ring

theorem diskAdd_comm (s x : ℝ) : diskAdd s x=diskAdd x s := by
  unfold diskAdd
  congr 1 <;> ring

theorem diskAdd_mono_left {s t x : ℝ} (hs : 0≤s) (hst : s≤t)
    (hx : 0≤x) (hx' : x≤1) : diskAdd s x≤diskAdd t x := by
  have ht : 0≤t := hs.trans hst
  have hden₁ : 0<1+s*x := by positivity
  have hden₂ : 0<1+t*x := by positivity
  rw [diskAdd,diskAdd,div_le_div_iff₀ hden₁ hden₂]
  have hsq : 0≤1-x^2 := by nlinarith
  have hh := mul_nonneg (sub_nonneg.mpr hst) hsq
  nlinarith only [hh]

theorem common_mono {s t z : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t<1)
    (hz : 0≤z) (hz' : z≤1) : commonRadius s z≤commonRadius t z := by
  have ht0 : 0≤t := hs.trans hst
  have hden₁ := common_den_pos hs (hst.trans_lt ht) hz hz'
  have hden₂ := common_den_pos (hs.trans hst) ht hz hz'
  rw [commonRadius,commonRadius,div_le_div_iff₀ hden₁ hden₂]
  have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hz'))
    (show 0≤1+z*s*t by positivity)
  nlinarith only [hh]

theorem line_mono {s t z : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t<1)
    (hz : 0≤z) (hz' : z≤1) : lineRadius s z≤lineRadius t z := by
  rw [line_as_diskAdd hs (hst.trans_lt ht) hz hz',line_as_diskAdd (hs.trans hst) ht hz hz']
  have hsC := common_range hs (hst.trans_lt ht) hz hz'
  calc
    diskAdd s (commonRadius s z)≤diskAdd t (commonRadius s z) :=
      diskAdd_mono_left hs hst hsC.1 hsC.2.le
    _ = diskAdd (commonRadius s z) t := diskAdd_comm _ _
    _ ≤ diskAdd (commonRadius t z) t :=
      diskAdd_mono_left hsC.1 (common_mono hs hst ht hz hz') (hs.trans hst) ht.le
    _ = diskAdd t (commonRadius t z) := diskAdd_comm _ _

theorem plane_mono {s t z : ℝ} (hst : s≤t) (hz : 0≤z) : planeRadius s z≤planeRadius t z :=
  mul_le_mul_of_nonneg_left hst hz

theorem common_width_identity {s z : ℝ} (hs : 0≤s) (hs' : s<1) (hz : 0≤z) (hz' : z≤1) :
    width s*width (-(planeRadius s z))=width (commonRadius s z) ∧
    width (commonRadius s z)*width s=width (lineRadius s z) := by
  have hp := plane_range hs hs' hz hz'
  have hc := common_range hs hs' hz hz'
  constructor
  · rw [common_as_diskAdd]
    exact (width_diskAdd (by linarith) hs' (by linarith) (by linarith)).symm
  · rw [line_as_diskAdd hs hs' hz hz',width_diskAdd (by linarith) hs' (by linarith) hc.2]
    ring

end Strichartz.ArcBounds.CommonWidth
