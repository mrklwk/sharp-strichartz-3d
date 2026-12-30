module

public import Strichartz.ProjectFactorYoung
import all Strichartz.ProjectFactorYoung

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The 0.834 product estimate in terms of the planar projection
of the line times a Gaussian of the same width as the plane.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Line
open Lens Extract Collision ProductL2 Variational SmoothMax

private theorem period_shift {θ : ℝ} (ht : θ ∈ window) : θ+π ∉ window := by
  intro h
  linarith [ht.1,h.2]

def tested (v q : LineH) : ℝ :=
  ‖pairProj (generators Plane₂) (Cube.separatedInput v q) (Cube.separatedInput v q)‖^2

theorem fourth_projection (v w : LineH) :
    Integrable (fourth v w) ∧ (∫ z, fourth v w z) = tested v w := by
  let p := Cube.separatedInput v w
  let q := p
  letI : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    unfold Plane
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hm : Measurable (fourthField p q) := by
    rw [← pairOsc_sq]
    exact (measurable_pairOsc p q).norm.pow_const (2:ℕ)
  have hi := (plane_projection p q).1
  let u := fun z => 4*‖planeRep p z‖^2 * ‖planeRep q z‖^2
  have hu : Measurable u :=
    (measurable_const.mul ((planeRep_measurable p).norm.pow_const (2:ℕ))).mul
      ((planeRep_measurable q).norm.pow_const (2:ℕ))
  have how (θ : ℝ) (ht : θ ∈ window) (x : Plane) :
      fourthField p q (θ,x) = ((cos θ)⁻¹)^(Module.finrank ℝ Plane+2) *
        (π/2 * u (time θ,(cos θ)⁻¹ • x)) := by
    have hd : Module.finrank ℝ Plane + 2 = 4 := by simp [Plane,Module.finrank_prod]
    simp only [u,fourthField,Strichartz.Space.plane,planeOsc,if_pos ht,planeFirst,norm_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,hd]
    ring
  have hor (θ : ℝ) (ht : θ ∈ window) (x : Plane) :
      fourthField p q (θ+π,x) = fourthField p q (θ,-x) := by
    simp only [fourthField,Strichartz.Space.plane,planeOsc,if_neg (period_shift ht),
      if_pos ht,add_sub_cancel_right]
  obtain ⟨hiu,he⟩ := Polar.angular_inverse (show 0 < π/2 by positivity) hu hm hi how hor
  rw [show π/(2*(π/2)) = 1 by field_simp,one_mul] at he
  exact ⟨hiu,he.trans (plane_projection p q).2⟩

theorem product_affine {a : ℂ} {p : PlaneH} {q v : LineH}
    (hp : Width a p) (hq : Width a q) (hv : ‖v‖ = 1) :
    J (separatedInput p v) ≤ (278/1000 + 278/367 * tested v q) * constant := by
  obtain ⟨iF,eF⟩ := slice_full (separatedInput p v)
  obtain ⟨iG,eG⟩ := slice_full (separatedInput p q)
  obtain ⟨iP,eP⟩ := fourth_projection v q
  rw [Measure.volume_eq_prod] at eP
  have ha := iG.const_mul (278/1000)
  have hb := iP.integral_prod_left.const_mul (278/367*constant)
  have hl := integral_mono_ae iF (ha.add hb) (by
    filter_upwards [matched_moments hp hq,iP.prod_right_ae] with t ht ht'
    obtain ⟨r,hr,h₁,h₂,h₃⟩ := ht
    dsimp only [Pi.add_apply]
    rw [slice_product,slice_product,h₁,h₂]
    exact slice_bound hr hv ht' h₃)
  rw [integral_add' ha hb,integral_const_mul,integral_const_mul,eF,eG,
    (show J (separatedInput p q) = constant from (hp.product hq).equality),← integral_prod _ iP,eP] at hl
  linarith only [hl]

theorem product_bound {a : ℂ} {p : PlaneH} {q v : LineH}
    (hp : Width a p) (hq : Width a q) (hv : ‖v‖ = 1)
    (ht : tested v q ≤ 734/1000) :
    J (separatedInput p v) ≤ (834/1000) * value J := by
  apply (product_affine hp hq hv).trans
  exact mul_le_mul (by linarith only [ht]) gaussian_le_value constant_pos.le (by norm_num)

theorem product_of_difference {a : ℂ} {p : PlaneH} {q v : LineH} {D : ℝ}
    (hp : Width a p) (hq : Width a q) (hv : ‖v‖ = 1)
    (ht : tested v q ≤ (1+D)/2) (hd : D ≤ Projection.modelMass) :
    J (separatedInput p v) ≤ (834/1000) * value J :=
  product_bound hp hq hv (by linarith only [ht,hd,Projection.mass_lt])

end Strichartz.Free.Gauss.Line
