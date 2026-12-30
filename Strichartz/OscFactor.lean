module

public import Strichartz.OscPlane
import all Strichartz.OscPlane
public import Strichartz.OscTrace
import all Strichartz.OscTrace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The mixed physical weight factors into a planar Gaussian, the
time measure, and the reciprocal squared line trace. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Line.Fock.Basis OscTime Lens

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem radius_measurable : Measurable w.radius := by
  have hc : Continuous (nu a) :=
    continuous_const.div (d_cont a).norm (fun t => norm_ne_zero_iff.mpr (d_ne hp.2.1 t))
  have hd (c : ℂ) : Continuous (Line.Fock.Basis.center a c) := by
    unfold Line.Fock.Basis.center
    fun_prop
  unfold radius
  fun_prop

private theorem mixed_scalar {r : ℝ} (hr : 0 < r) (n x y f g : ℝ) :
    2*(307/200)*√2 * (r⁻¹ * exp ((93/200)*n^2*(x^2+y^2))) *
      ((r * exp (-n^2*x^2) * (r * exp (-n^2*y^2))) * f^2) * g^2 =
    2*r^2*√2 * (307/200 * exp (-(107/200)*n^2*x^2) * exp (-(107/200)*n^2*y^2)) *
      (g*f)^2 / r := by
  have he : exp ((93/200)*n^2*(x^2+y^2)) * (exp (-n^2*x^2) * exp (-n^2*y^2)) =
      exp (-(107/200)*n^2*x^2) * exp (-(107/200)*n^2*y^2) := by
    simp only [← exp_add]
    congr 1
    ring
  calc
    _ = 2*(307/200)*√2 * (r⁻¹*r^2) *
        (exp ((93/200)*n^2*(x^2+y^2)) * (exp (-n^2*x^2) * exp (-n^2*y^2))) *
        (g*f)^2 := by ring
    _ = _ := by
      rw [he]
      field_simp

theorem mixed_factor (v : LineH) (G : H) (t : ℝ) :
    ∀ᵐ z : Lens.Space, Projection.Schur.M w.radius (Free.U (separatedInput p v))
      (Free.U G) (t,z) = OscTime.μ a t * √2 * w.panel t z.1 *
        ‖Free.U G (t,z) * lineFlow t v z.2‖^2 / ‖traceFn hp.2.1 t 0 0‖^2 := by
  have hμ : μ a t = 2 * (nu a t / √π)^2 := by
    rw [μ,div_pow,sq_sqrt pi_pos.le,nu,div_pow,sq_sqrt hp.2.1.le]
    unfold OscTime.d denom
    ring
  have h₀ := w.pulse_spatial 0 0 v t
  rw [w.pulse_zero] at h₀
  have hxy : ∀ᵐ X : Plane,
      ‖lineFlow t (shift hp.2.1 w.c 0) X.1‖^2 =
        nu a t / √π * exp (-(nu a t)^2*(X.1-Line.Fock.Basis.center a w.c t)^2) ∧
      ‖lineFlow t (shift hp.2.1 w.d 0) X.2‖^2 =
        nu a t / √π * exp (-(nu a t)^2*(X.2-Line.Fock.Basis.center a w.d t)^2) := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (flow_ground_sq hp.2.1 w.c t),
      Measure.quasiMeasurePreserving_snd.ae (flow_ground_sq hp.2.1 w.d t)] with X hx hy
    exact ⟨hx,hy⟩
  rw [Measure.volume_eq_prod] at h₀ ⊢
  filter_upwards [h₀,Measure.quasiMeasurePreserving_fst.ae hxy] with z hz hx
  rw [Projection.Schur.M,hz,hμ,traceFn_sq]
  simp only [norm_mul,w.norm,one_mul,mul_pow,hx.1,hx.2,panel,radius,Mixed.attenuation]
  rw [show √π / nu a t = (nu a t / √π)⁻¹ from (inv_div _ _).symm]
  rw [← mul_pow ‖Free.U G (t,z)‖ ‖lineFlow t v z.2‖]
  exact mixed_scalar (div_pos (nu_pos hp.2.1 t) (sqrt_pos.mpr pi_pos)) _ _ _ _ _

end Strichartz.Free.Gauss.Signed.Coordinates
