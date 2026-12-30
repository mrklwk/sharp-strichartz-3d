module

public import Strichartz.OscPhysical
import all Strichartz.OscPhysical
public import Strichartz.OscAxisDefs
import all Strichartz.OscAxisDefs
public import Strichartz.CubePlane
import all Strichartz.CubePlane

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The physical scale is fixed by the plane width and its moving
center. Its square gives a bounded weight after the time change. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Line.Fock.Basis OscTime Lens
variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem attenuation_cont (ha : 0 < a.re) (c : ℂ) :
    Continuous (fun z : ℝ × ℝ => attenuation a c z.1 z.2) := by
  have hc : Continuous (nu a) :=
    continuous_const.div (d_cont a).norm (fun t => norm_ne_zero_iff.mpr (d_ne ha t))
  have hd : Continuous (Line.Fock.Basis.center a c) := by unfold Line.Fock.Basis.center; fun_prop
  unfold attenuation
  fun_prop

theorem attenuation_le (a c : ℂ) (t s : ℝ) : attenuation a c t s ≤ 1 := by
  rw [attenuation,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)

def density (z : Domain) := μ a z.1 * (193/100) *
    (attenuation a w.c z.1 z.2.1.1 * attenuation a w.d z.1 z.2.1.2)

theorem density_cont : Continuous w.density := by
  have hc : Continuous (nu a) :=
    continuous_const.div (OscTime.d_cont a).norm (fun t => norm_ne_zero_iff.mpr (d_ne hp.2.1 t))
  have hd (c : ℂ) : Continuous (Line.Fock.Basis.center a c) := by unfold Line.Fock.Basis.center; fun_prop
  have hm := μ_cont hp.2.1
  unfold density attenuation
  fun_prop

theorem density_le (z : Domain) : w.density z ≤ 2*μ a z.1 := by
  have h := μ_pos hp.2.1 z.1
  have ht := mul_le_one₀ (attenuation_le a w.c z.1 z.2.1.1)
    (show 0 ≤ attenuation a w.d z.1 z.2.1.2 from (Real.exp_pos _).le)
    (attenuation_le a w.d z.1 z.2.1.2)
  have hm : 0 ≤ μ a z.1 * (193/100) := by positivity
  exact (mul_le_of_le_one_right hm ht).trans (by linarith only [h])

def weight : Weight a where
  val := w.density
  pos := hp.2.1
  meas := w.density_cont.measurable
  nn z := by have h := μ_pos hp.2.1 z.1; unfold density attenuation; positivity
  le := w.density_le

def radius (z : Domain) : ℝ :=
  √π / nu a z.1 * Real.exp ((93/200)*(nu a z.1)^2 *
    ((z.2.1.1-Line.Fock.Basis.center a w.c z.1)^2+(z.2.1.2-Line.Fock.Basis.center a w.d z.1)^2))

theorem radius_pos (z : Domain) : 0 < w.radius z := by
  have h := nu_pos hp.2.1 z.1
  unfold radius
  positivity


theorem weight_radius (z : Domain) : w.weight.val z = 2*(193/100)/(w.radius z)^2 := by
  have ht : μ a z.1 = 2*(nu a z.1)^2/π := by
    rw [μ,nu,div_pow,sq_sqrt hp.2.1.le]
    unfold OscTime.d denom
    ring
  simp only [weight,density,ht,attenuation,radius,mul_pow,div_pow,sq_sqrt pi_pos.le,
    ← Real.exp_add,← Real.exp_natCast_mul,Nat.cast_ofNat]
  rw [show -(93/100)*(nu a z.1)^2*(z.2.1.1-Line.Fock.Basis.center a w.c z.1)^2 +
      -(93/100)*(nu a z.1)^2*(z.2.1.2-Line.Fock.Basis.center a w.d z.1)^2 =
      -(2*((93/200)*(nu a z.1)^2*((z.2.1.1-Line.Fock.Basis.center a w.c z.1)^2+
        (z.2.1.2-Line.Fock.Basis.center a w.d z.1)^2))) by ring,Real.exp_neg]
  have h := nu_pos hp.2.1 z.1
  field_simp

theorem pair_square (G : H) (z : Domain) :
    w.weight.pair G G z = (Projection.Schur.B w.radius (Free.U G) z : ℂ) := by
  rw [Weight.pair,Complex.conj_mul',w.weight_radius,Projection.Schur.B,
    Complex.ofReal_mul,Complex.ofReal_pow]

theorem square_integrable (G : H) : Integrable (Projection.Schur.B w.radius (Free.U G)) := by
  have he := (w.weight.pair_int G G).re
  exact he.congr (.of_forall fun z => by
    change (w.weight.pair G G z).re = _
    rw [w.pair_square,Complex.ofReal_re])

end Strichartz.Free.Gauss.Signed.Coordinates
