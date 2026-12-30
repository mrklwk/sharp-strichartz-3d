module

public import Strichartz.BasisFrame
import all Strichartz.BasisFrame
public import Strichartz.BasisBeam
import all Strichartz.BasisBeam
public import Strichartz.SwapCircle
import all Strichartz.SwapCircle

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Coherent plane packets and the scalar action of the exchange reflection.
The sum of the two parameters is unchanged and their difference is
reflected through the line perpendicular to the direction of exchange. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open ProductL2 Line.Fock

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

def pulse (x y : ℂ) :=
  w.phase • Cube.separatedInput (Basis.shift hp.2.1 w.c x) (Basis.shift hp.2.1 w.d y)

theorem pulse_zero : w.pulse 0 0 = p := by
  rw [pulse,Basis.shift_zero,Basis.shift_zero]
  exact w.ground.symm

def twistDot (θ : ℝ) (x y u v : ℂ) : ℂ := (x-u) * ↑(cos θ) + (y-v) * ↑(sin θ)

def twistX (θ : ℝ) (x y u v : ℂ) : ℂ := x - twistDot θ x y u v * ↑(cos θ)
def twistY (θ : ℝ) (x y u v : ℂ) : ℂ := y - twistDot θ x y u v * ↑(sin θ)
def twistU (θ : ℝ) (x y u v : ℂ) : ℂ := u + twistDot θ x y u v * ↑(cos θ)
def twistV (θ : ℝ) (x y u v : ℂ) : ℂ := v + twistDot θ x y u v * ↑(sin θ)

theorem twist_sum_x (θ : ℝ) (x y u v : ℂ) :
    twistX θ x y u v + twistU θ x y u v = x + u := by
  unfold twistX twistU
  ring

theorem twist_sum_y (θ : ℝ) (x y u v : ℂ) :
    twistY θ x y u v + twistV θ x y u v = y + v := by
  unfold twistY twistV
  ring

private theorem trig (θ : ℝ) : (↑(cos θ) : ℂ)^2 + (↑(sin θ) : ℂ)^2 = 1 := by
  exact_mod_cast cos_sq_add_sin_sq θ

theorem twist_diff_x (θ : ℝ) (x y u v : ℂ) :
    twistX θ x y u v - twistU θ x y u v =
      -(↑(cos (2*θ)):ℂ) * (x-u) - ↑(sin (2*θ)) * (y-v) := by
  rw [twistX,twistU,twistDot,cos_two_mul,sin_two_mul]
  push_cast
  ring

theorem twist_diff_y (θ : ℝ) (x y u v : ℂ) :
    twistY θ x y u v - twistV θ x y u v =
      -(↑(sin (2*θ)):ℂ) * (x-u) + ↑(cos (2*θ)) * (y-v) := by
  rw [twistY,twistV,twistDot,cos_two_mul,sin_two_mul]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_ofNat,
    Complex.ofReal_one]
  linear_combination -2*(y-v) * trig θ

theorem twist_sq (θ : ℝ) (x y u v : ℂ) :
    twistX θ x y u v ^ 2 + twistY θ x y u v ^ 2 +
      twistU θ x y u v ^ 2 + twistV θ x y u v ^ 2 = x^2 + y^2 + u^2 + v^2 := by
  let t := twistDot θ x y u v
  have ht : (x-u) * ↑(cos θ) + (y-v) * ↑(sin θ) = t := rfl
  change (x - t * ↑(cos θ))^2 + (y - t * ↑(sin θ))^2 +
    (u + t * ↑(cos θ))^2 + (v + t * ↑(sin θ))^2 = _
  linear_combination 2*t^2 * trig θ - 2*t * ht

end Strichartz.Free.Gauss.Signed.Coordinates
