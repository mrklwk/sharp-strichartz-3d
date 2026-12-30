module

public import Strichartz.ProjectFactorShape
import all Strichartz.ProjectFactorShape

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A rational supporting line for the product mass -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss.Line
open Lens Extract

theorem coeff : 1 ≤ 27*(278/1000)*(278/367)^2*constant := by
  have hk : 2323/10000 ≤ constant := by
    apply (sq_le_sq₀ (by norm_num) constant_pos.le).mp
    rw [constant_square]
    norm_num
  linarith only [hk]

private theorem cube_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z^3 ≤ 27/4 * x * y^2) : z ≤ x + y := by
  have hu : z^3 ≤ (x+y)^3 := by
    linarith only [hz,show 0 ≤ (2*x-y)^2*(x+4*y) by positivity]
  by_contra! h
  exact (not_lt.mpr hu) (pow_lt_pow_left₀ h (by positivity) (by decide))

theorem moment_young {r : ℝ} (hr : 0 < r) (w : ℂ) :
    moment r (10/3)^2 * ‖w‖^(10/3:ℝ) ≤
      (278/1000*moment r (10/3)^3)*‖w‖^2 +
      (278/367*constant)*(4*‖w‖^4*moment r 4) := by
  have hm := moment_pos hr (by norm_num : (0:ℝ) < 10/3)
  have hn := moment_pos hr (by norm_num : (0:ℝ) < 4)
  have hc := constant_pos
  apply cube_bound (by positivity) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (norm_nonneg _),
    show (10/3:ℝ)*↑(3:ℕ) = ↑(10:ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ 27*(278/1000)*(278/367)^2*constant*((moment r (10/3)^2)^3*‖w‖^10) :=
      le_mul_of_one_le_left (by positivity) coeff
    _ = 27*(278/1000)*(278/367)^2*constant*
        ((moment r (10/3)^3)*(4*constant*moment r 4^2)*‖w‖^10) := by
      rw [← moment_cube hr]
      ring
    _ = _ := by ring

def fourth (v q : LineH) (z : ℝ × Plane) :=
  4*‖planeRep (Cube.separatedInput v q) z‖^2*‖planeRep (Cube.separatedInput v q) z‖^2

theorem fourth_marginal (v q : LineH) (t : ℝ) :
    (fun y => ∫ x, fourth v q (t,(y,x))) =ᵐ[volume]
      fun y => 4*‖lineRep v (t,y)‖^4*(∫ x, ‖lineRep q (t,x)‖^4) := by
  have hf := Cube.flow_factor_rep t v q
  rw [Measure.volume_eq_prod] at hf
  filter_upwards [Measure.ae_ae_of_ae_prod hf] with y hy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  unfold fourth
  rw [hx,norm_mul]
  ring

theorem slice_bound {q v : LineH} {t r : ℝ} (hr : 0 < r) (hv : ‖v‖ = 1)
    (h₄ : Integrable (fun x => fourth v q (t,x)))
    (hm : (∫ x, ‖lineRep q (t,x)‖^4) = moment r 4) :
    moment r (10/3)^2 * Strichartz.mass volume (fun y => lineRep v (t,y)) ≤
      278/1000 * (moment r (10/3)^2 * moment r (10/3)) +
      (278/367*constant) * (∫ x, fourth v q (t,x)) := by
  have ip : Integrable (fun x : ℝ × ℝ => fourth v q (t,x)) (volume.prod volume) := h₄
  have ia := (line_unit hv t).1.const_mul (278/1000*moment r (10/3)^3)
  have ib := ip.integral_prod_left.const_mul (278/367*constant)
  have hb := integral_mono_of_nonneg
    (f := fun y => moment r (10/3)^2 * ‖lineRep v (t,y)‖^(10/3:ℝ))
    (ae_of_all _ (fun _ => by dsimp; positivity)) (ia.add ib) (by
      filter_upwards [fourth_marginal v q t] with y hy
      dsimp only [Pi.add_apply] at *
      rw [hy,hm]
      exact moment_young hr _)
  rw [integral_add' ia ib,integral_const_mul,integral_const_mul,integral_const_mul,
    ← integral_prod _ ip,(line_unit hv t).2,mul_one,pow_succ (moment _ _) 2] at hb
  exact hb

end Strichartz.Free.Gauss.Line
