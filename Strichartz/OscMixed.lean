module

public import Strichartz.OscMixedAxis
import all Strichartz.OscMixedAxis
public import Strichartz.OrbitPulse
import all Strichartz.OrbitPulse
public import Strichartz.CubePlane
import all Strichartz.CubePlane

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The planar Gaussian pairing for the mixed term. The two line integrals
factor, and the factor 307/200 cancels the square of their common amplitude. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates.Mixed
open Line.Fock Line.Fock.Basis

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem pulse_factor (t : ℝ) (x y : ℂ) :
    ∀ᵐ X : Lens.Plane ∂volume, planeFlow t (w.pulse x y) (WithLp.toLp 2 X) =
      w.phase * (lineFlow t (shift hp.2.1 w.c x) X.1 * lineFlow t (shift hp.2.1 w.d y) X.2) := by
  have hlin (z : ℂ) (u : PlaneH) :
      planeFlow t (z • u) = z • planeFlow t u := map_smul (DimFlow.evolve t) z u
  rw [pulse,hlin,Cube.flow_factor]
  let f := lineFlow t (shift hp.2.1 w.c x)
  let g := lineFlow t (shift hp.2.1 w.d y)
  filter_upwards [plane_coord_preserving.quasiMeasurePreserving.ae
      (Lp.coeFn_smul w.phase (Cube.separatedInput f g)),
    plane_coord_preserving.quasiMeasurePreserving.ae (Cube.factor_ae f g)] with X hs hf
  exact hs.trans (congrArg (w.phase * ·) hf)

private theorem plane_factor (t : ℝ) (x y u v : ℂ) :
    (fun X : Lens.Plane =>
      (↑(307/200*attenuation a w.c t X.1*attenuation a w.d t X.2:ℝ):ℂ) *
        (conj (planeFlow t (w.pulse x y) (WithLp.toLp 2 X)) *
          planeFlow t (w.pulse u v) (WithLp.toLp 2 X))) =ᵐ[volume]
    (fun X => (307/200:ℂ) * (axisPair hp.2.1 w.c t x u X.1 * axisPair hp.2.1 w.d t y v X.2)) := by
  filter_upwards [pulse_factor w t x y,pulse_factor w t u v] with X h₁ h₂
  rw [h₁,h₂,map_mul,mul_mul_mul_comm (conj w.phase),Complex.conj_mul',w.norm,
    map_mul,axisPair,axisPair]
  push_cast
  ring

private theorem amplitude_sq {r : ℝ} (hr : 0 < r) :
    (307/200:ℂ) * ((↑(r / √π):ℂ) * ((π:ℂ) / ↑((307/200)*r^2:ℝ))^(1/2:ℂ))^2 = 1 := by
  rw [mul_pow,← Complex.cpow_mul_nat,show (1/2:ℂ) * ↑(2:ℕ) = 1 by norm_num,Complex.cpow_one,
    ← Complex.ofReal_pow,div_pow,sq_sqrt pi_pos.le]
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp

theorem plane_integral (t : ℝ) (x y u v : ℂ) :
    (∫ X : Lens.Plane,
      (↑(307/200*attenuation a w.c t X.1*attenuation a w.d t X.2:ℝ):ℂ) *
        (conj (planeFlow t (w.pulse x y) (WithLp.toLp 2 X)) *
          planeFlow t (w.pulse u v) (WithLp.toLp 2 X))) =
    Complex.exp (axis a t x u + axis a t y v) := by
  calc
    _ = ∫ X : Lens.Plane, (307/200:ℂ) *
        (axisPair hp.2.1 w.c t x u X.1 * axisPair hp.2.1 w.d t y v X.2) :=
      integral_congr_ae (plane_factor w t x y u v)
    _ = _ := by
      rw [Measure.volume_eq_prod]
      erw [integral_const_mul (307/200:ℂ),integral_prod_mul (axisPair hp.2.1 w.c t x u)
        (axisPair hp.2.1 w.d t y v)]
      let A : ℂ := (↑(nu a t / √π):ℂ) *
        ((π:ℂ) / ↑((307/200)*(nu a t)^2:ℝ))^(1/2:ℂ)
      calc
        _ = (307/200:ℂ) * ((A * Complex.exp (axis a t x u)) *
            (A * Complex.exp (axis a t y v))) :=
          congrArg₂ (fun z z' : ℂ => (307/200:ℂ) * (z*z'))
            (axis_integral hp.2.1 w.c t x u) (axis_integral hp.2.1 w.d t y v)
        _ = _ := by
          rw [mul_mul_mul_comm A (Complex.exp (axis a t x u)),← sq,← mul_assoc,
            amplitude_sq (nu_pos hp.2.1 t),one_mul,Complex.exp_add]

theorem plane_integrable (t : ℝ) (x y u v : ℂ) :
    Integrable (fun X : Lens.Plane =>
      (↑(307/200*attenuation a w.c t X.1*attenuation a w.d t X.2:ℝ):ℂ) *
        (conj (planeFlow t (w.pulse x y) (WithLp.toLp 2 X)) *
          planeFlow t (w.pulse u v) (WithLp.toLp 2 X))) :=
  Integrable.of_integral_ne_zero
    ((plane_integral w t x y u v).trans_ne (Complex.exp_ne_zero _))

end Strichartz.Free.Gauss.Signed.Coordinates.Mixed
