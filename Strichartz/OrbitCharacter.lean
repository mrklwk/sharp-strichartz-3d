module

public import Strichartz.OrbitCoeff
import all Strichartz.OrbitCoeff

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reflection in the difference variable exchanges the circular coordinates.
The sum variables do not change. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Line.Fock.Basis (mix)

def minus (x y : ℂ) := mix x (-Complex.I*y)
def plus (x y : ℂ) := mix x (Complex.I*y)
def rot (θ : ℝ) := -Complex.exp (2*(θ:ℂ)*Complex.I)
def back (θ : ℝ) := -Complex.exp (-(2*(θ:ℂ))*Complex.I)

theorem rot_back (θ : ℝ) : conj (rot θ) = back θ := by
  simp only [rot,back,map_neg,← Complex.exp_conj,map_mul,map_ofNat,
    Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_mul]

theorem back_rot (θ : ℝ) : conj (back θ) = rot θ := by rw [← rot_back]; simp

theorem rot_form (θ : ℝ) :
    rot θ = -((Real.cos (2*θ):ℂ) + ↑(Real.sin (2*θ))*Complex.I) := by
  rw [rot,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  push_cast
  rfl

theorem back_form (θ : ℝ) :
    back θ = -((Real.cos (2*θ):ℂ) - ↑(Real.sin (2*θ))*Complex.I) := by
  rw [← rot_back,rot_form,map_neg,map_add,map_mul,Complex.conj_I,
    Complex.conj_ofReal,Complex.conj_ofReal,mul_neg,sub_eq_add_neg]

theorem minus_sum (θ : ℝ) (x y u v : ℂ) :
    mix (minus (twistX θ x y u v) (twistY θ x y u v))
      (minus (twistU θ x y u v) (twistV θ x y u v)) =
    mix (minus x y) (minus u v) := by
  unfold minus mix
  rw [show twistU θ x y u v = x+u - twistX θ x y u v from
    eq_sub_of_add_eq' (twist_sum_x θ x y u v),
    show twistV θ x y u v = y+v - twistY θ x y u v from
    eq_sub_of_add_eq' (twist_sum_y θ x y u v)]
  ring

theorem plus_sum (θ : ℝ) (x y u v : ℂ) :
    mix (plus (twistX θ x y u v) (twistY θ x y u v))
      (plus (twistU θ x y u v) (twistV θ x y u v)) =
    mix (plus x y) (plus u v) := by
  unfold plus mix
  rw [show twistU θ x y u v = x+u - twistX θ x y u v from
    eq_sub_of_add_eq' (twist_sum_x θ x y u v),
    show twistV θ x y u v = y+v - twistY θ x y u v from
    eq_sub_of_add_eq' (twist_sum_y θ x y u v)]
  ring


private theorem diff (x y u v b : ℂ) :
    mix (mix x (b*y)) (-mix u (b*v)) =
      ((↑√2:ℂ)/2)^2 * ((x-u)+b*(y-v)) := by unfold mix; ring

theorem minus_diff (θ : ℝ) (x y u v : ℂ) :
    mix (minus (twistX θ x y u v) (twistY θ x y u v))
      (-minus (twistU θ x y u v) (twistV θ x y u v)) =
    back θ * mix (plus x y) (-plus u v) := by
  unfold minus plus
  rw [diff,diff,twist_diff_x,twist_diff_y,back_form,mul_left_comm _ (_ ^ 2)]
  congr 1
  linear_combination -(↑(Real.sin (2*θ)):ℂ)*(y-v)*Complex.I_sq

theorem plus_diff (θ : ℝ) (x y u v : ℂ) :
    mix (plus (twistX θ x y u v) (twistY θ x y u v))
      (-plus (twistU θ x y u v) (twistV θ x y u v)) =
    rot θ * mix (minus x y) (-minus u v) := by
  unfold minus plus
  rw [diff,diff,twist_diff_x,twist_diff_y,rot_form,mul_left_comm _ (_ ^ 2)]
  congr 1
  linear_combination -(↑(Real.sin (2*θ)):ℂ)*(y-v)*Complex.I_sq

end Strichartz.Free.Gauss.Signed.Coordinates
