module

public import Strichartz.RadialAssembly30CheckExpr
import all Strichartz.RadialAssembly30CheckExpr

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Remaining sign tests for each time row use the same exact polynomial checker. -/
noncomputable section
open Real
namespace Strichartz.Free.TwoArcs

def positiveCubeRoot (t : ℝ) : ℝ := (1+t^2)^((3:ℝ)⁻¹)

theorem positiveCubeRoot_pos (t : ℝ) : 0<positiveCubeRoot t :=
  rpow_pos_of_pos (by positivity) _

theorem positiveCubeRoot_cube (t : ℝ) : (positiveCubeRoot t)^3=1+t^2 := by
  simpa only [positiveCubeRoot, Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (n:=3) (by positivity : (0:ℝ)≤1+t^2) (by decide)

end Strichartz.Free.TwoArcs
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.TimeExpr
open TwoArcs

theorem admissible_sound (r : TimeRow) (tc δ Z k S I₁ I₂ J₁ J₂ E₁ E₂ : ℝ)
    {v : Fin 24 → Interval}
    (hv : ∀i,(v i).Contains (values r tc δ Z k S I₁ I₂ J₁ J₂ E₁ E₂ i))
    (hc : r.coefficients.Valid)
    (hsupport : Strichartz.SupportingLine r.a r.β ((1-r.a)^2+r.β)
      ((4-14*r.a+10*(r.a^2+r.β))/3))
    (ha : r.a<1) (hβ : 0≤r.β) (hj : r.j≤1) (hp : 0<r.p)
    (hq₀ : 0<r.q₀) (hq : r.q₀≤r.q₁)
    (hr : radius.check v=true) (hH : H.check v=true)
    {u : ℝ} (hu : |u|≤1) (ht : 0≤tc+δ*u) : (r.data (tc+δ*u)).Admissible (tc+δ*u) := by
  have hr' := radius.check_sound hv hr hu
  have hH' := H.check_sound hv hH hu
  rw [eval_radius] at hr'
  rw [eval_H] at hH'
  exact fromParameters_admissible hc hsupport ha hβ ht hj hp hq₀ hq hr'.le hH'.le

theorem amp_nonneg (r : TimeRow) {t : ℝ} (ht : 0≤t) (hj : r.j≤1)
    (hr : 0≤r.radius t) : 0≤r.amp t := by
  unfold TimeRow.amp
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht) hr) (sub_nonneg.mpr hj)

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.TimeExpr
