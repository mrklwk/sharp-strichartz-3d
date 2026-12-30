module

public import Strichartz.OscTime
import all Strichartz.OscTime
public import Strichartz.OrbitColumn
import all Strichartz.OrbitColumn
public import Strichartz.SignPlaneKernel
import all Strichartz.SignPlaneKernel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Rewriting the two Cartesian Gaussian factors in circular coordinates
separates the time-independent inner product from the two phase terms.
Time integration pairs equal powers of these terms. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Line.Fock.Basis (mix)
open OscTime

def axis (a : ℂ) (t : ℝ) (x u : ℂ) : ℂ :=
  (1-(Projection.Schur.y:ℂ))*conj x*u - (Projection.Schur.y:ℂ)/2 *
    (ρ a t*u^2 + conj (ρ a t)*(conj x)^2)

private theorem scale_sq : ((↑√2:ℂ)/2)^2 = 1/2 := by
  have hs : (↑√2 : ℂ)^2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [div_pow,hs]
  norm_num

theorem circular_square (x y : ℂ) : minus x y * plus x y = (x^2 + y^2)/2 := by
  unfold minus plus mix
  rw [mul_mul_mul_comm,← sq,scale_sq]
  linear_combination -y^2/2 * Complex.I_sq

theorem circular_inner (x y u v : ℂ) :
    conj (minus x y)*minus u v + conj (plus x y)*plus u v = conj x*u + conj y*v := by
  simp only [minus,plus,mix,map_mul,map_add,map_div₀,map_ofNat,Complex.conj_ofReal,
    map_neg,Complex.conj_I]
  rw [mul_mul_mul_comm,← sq,scale_sq,mul_mul_mul_comm ((↑√2:ℂ)/2),← sq,scale_sq]
  linear_combination -conj y*v * Complex.I_sq

private def factor (x y : ℂ) := -(Projection.Schur.y:ℂ) * (minus x y * plus x y)

private def base (x y u v : ℂ) :=
  Complex.exp ((1-(Projection.Schur.y:ℂ)) *
    (conj (minus x y)*minus u v + conj (plus x y)*plus u v))

private theorem axes_eq (a : ℂ) (t : ℝ) (x y u v : ℂ) :
    (μ a t:ℂ) * Complex.exp (axis a t x u + axis a t y v) =
      base x y u v * ((μ a t:ℂ) *
        Complex.exp (factor u v*ρ a t + conj (factor x y)*conj (ρ a t))) := by
  rw [base,mul_left_comm,← Complex.exp_add,circular_inner]
  simp only [factor,axis,circular_square,map_neg,map_add,map_mul,map_pow,map_div₀,map_ofNat,
    Complex.conj_ofReal]
  congr 2
  ring

private theorem factor_mul (x y u v : ℂ) :
    factor u v * conj (factor x y) = (Projection.Schur.y:ℂ)^2 *
      (conj (minus x y)*minus u v) * (conj (plus x y)*plus u v) := by
  simp only [factor,map_neg,map_mul,Complex.conj_ofReal]
  ring

variable {a : ℂ} (ha : 0 < a.re)
include ha

theorem axes_integrable (x y u v : ℂ) :
    Integrable (fun t : ℝ => (μ a t:ℂ) * Complex.exp (axis a t x u + axis a t y v)) := by
  simp_rw [axes_eq]
  exact (time_integrable ha (factor u v) (conj (factor x y))).const_mul _

theorem axes_integral (x y u v : ℂ) :
    (∫ t : ℝ, (μ a t:ℂ) * Complex.exp (axis a t x u + axis a t y v)) =
      Complex.exp ((1-(Projection.Schur.y:ℂ)) *
        (conj (minus x y)*minus u v + conj (plus x y)*plus u v)) *
      ∑' k : ℕ, ((Projection.Schur.y:ℂ)^2 * (conj (minus x y)*minus u v) *
        (conj (plus x y)*plus u v))^k / (k.factorial:ℂ)^2 := by
  simp_rw [axes_eq]
  erw [integral_const_mul (base x y u v) (fun t => (μ a t:ℂ) *
      Complex.exp (factor u v*ρ a t + conj (factor x y)*conj (ρ a t)))]
  erw [time_integral ha (factor u v) (conj (factor x y)),factor_mul,base]

end Strichartz.Free.Gauss.Signed.Coordinates
