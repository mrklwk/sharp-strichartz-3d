module

public import Strichartz.ProjectFactorNorm
import all Strichartz.ProjectFactorNorm

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Matched plane and line free Gaussian moments -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss.Line
open Lens Extract

def plate (r b c : ℝ) (x : Plane) := bell r b x.1 * bell r c x.2

theorem plate_pos (r b c : ℝ) (x : Plane) : 0 < plate r b c x :=
  mul_pos (exp_pos _) (exp_pos _)

theorem plate_power (r b c p : ℝ) : (∫ x, (plate r b c x)^p) = B r p ^ 2 := by
  have hb (y z : ℝ) : 0 ≤ bell r y z := (exp_pos _).le
  unfold plate Plane
  simp only [Real.mul_rpow (hb _ _) (hb _ _),Measure.volume_eq_prod]
  rw [integral_prod_mul (fun y => (bell r b y)^p) (fun z => (bell r c z)^p),
    bell_power,bell_power,sq]

theorem split_shape {p : PlaneH} {q : LineH} (hg : Gaussian (separatedInput p q)) :
    ∀ᵐ t : ℝ, ∃ r K b c d : ℝ, 0 < r ∧ 0 < K ∧
      ∀ᵐ x : Space ∂volume.prod volume,
        ‖planeRep p (t,x.1)‖ * ‖lineRep q (t,x.2)‖ =
        K * (plate r b c x.1 * bell r d x.2) := by
  obtain ⟨a,b,q',ha,h⟩ := hg.orbit
  haveI := Lens.haar
  filter_upwards [h] with t ht
  let s := a^2*t+b
  let z := q' t
  let D := 1+4*s^2
  have hd : 0 < D := by unfold D; positivity
  have he := (measurePreserving_add_right volume z).quasiMeasurePreserving.ae
    (gaussian_profile.formula s)
  refine ⟨a^2/(2*D),a^(3/2:ℝ)*(π^(-3/4:ℝ)*D^(-3/4:ℝ)),
    z.1.1/a,z.1.2/a,z.2/a,by positivity,by positivity,?_⟩
  change ∀ᵐ x : Space ∂volume, _
  filter_upwards [ht,(Measure.quasiMeasurePreserving_smul volume ha.ne').ae he,
    flow_factor_rep t p q] with x hx hx' hsplit
  rw [hsplit,norm_mul] at hx
  rw [hx,hx']
  unfold plate bell
  rw [← exp_add,← exp_add,← mul_assoc]
  congr 2
  change -((a*x.1.1+z.1.1)^2+(a*x.1.2+z.1.2)^2+(a*x.2+z.2)^2)/(2*D) = _
  field_simp
  ring

theorem matched_moments {a : ℂ} {p : PlaneH} {q : LineH} (hp : Width a p) (hq : Width a q) :
    ∀ᵐ t : ℝ, ∃ r : ℝ, 0 < r ∧
      Strichartz.mass volume (fun x => planeRep p (t,x)) = (moment r (10/3))^2 ∧
      Strichartz.mass volume (fun y => lineRep q (t,y)) = moment r (10/3) ∧
      (∫ y, ‖lineRep q (t,y)‖^4) = moment r 4 := by
  filter_upwards [split_shape (hp.product hq)] with t ht
  obtain ⟨r,K,b,c,d,hr,hk,he⟩ := ht
  have he' : ∀ᵐ z : ℝ × Plane ∂volume.prod volume,
      ‖lineRep q (t,z.1)‖*‖planeRep p (t,z.2)‖ = K*(bell r d z.1*plate r b c z.2) := by
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae he] with z hz
    rw [mul_comm, mul_comm (bell _ _ _)]
    exact hz
  have hb (x : ℝ) : 0 < bell r d x := exp_pos _
  have hd := plate_pos r b c
  have hl (w : ℝ) : (∫ y, ‖lineRep q (t,y)‖^w) = moment r w := by
    have ht := factor_power (f := fun x => planeRep p (t,x)) (g := fun y => lineRep q (t,y))
      hk hd hb he (line_unit hq.1 t).2 w
    rwa [bell_power,bell_power] at ht
  refine ⟨r,hr,?_,hl _,by simpa only [show (4:ℝ) = ↑(4:ℕ) by norm_num,
    Real.rpow_natCast] using hl 4⟩
  have ht := factor_power (g := fun x => planeRep p (t,x)) (f := fun y => lineRep q (t,y))
    hk hb hd he' (plane_unit hp.1 t).2 (10/3)
  rw [plate_power,plate_power,← Real.rpow_natCast_mul (B_pos hr (by norm_num : (0:ℝ) < 2)).le,
    mul_comm (↑(2:ℕ) : ℝ),Real.rpow_mul_natCast (B_pos hr (by norm_num : (0:ℝ) < 2)).le,
    ← div_pow] at ht
  exact ht

end Strichartz.Free.Gauss.Line
