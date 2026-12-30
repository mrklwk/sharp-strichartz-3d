module

public import Strichartz.SixCenterWidth
import all Strichartz.SixCenterWidth
public import Strichartz.SixProbe
import all Strichartz.SixProbe

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The tangent disk in the displaced Hermite windows -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Six
open Stability.SixProbe

variable {a : ℂ} (ha : 0 < a.re) (p : PhaseSpace)

theorem wave_first : first (wave ha p 0) a.re p.1 = wave ha p 1 := by
  apply Lp.ext
  filter_upwards [first_ae (wave_centered ha p) ha,wave_tangent ha p] with x hx hy
  rw [hx,hy.1,Gauss.Line.Fock.scale,Complex.ofReal_mul,mul_comm]

theorem wave_second : second (wave ha p 0) a.re p.1 = wave ha p 2 := by
  apply Lp.ext
  filter_upwards [second_ae (wave_centered ha p) ha,wave_tangent ha p] with x hx hy
  rw [hx,hy.2.1,Gauss.Line.Fock.scale,Complex.ofReal_mul,mul_comm]

theorem wave_third : radial (wave ha p 0) a.re p.1 = wave ha p 3 := by
  apply Lp.ext
  filter_upwards [radial_ae (wave_centered ha p) ha,wave_tangent ha p] with x hx hy
  rw [hx,hy.2.2,mul_comm]

theorem wave_curve (g : PlaneH) {a : ℂ} (ha : 0 < a.re) (p : PhaseSpace) :
    Nonempty (Stability.Curve g (‖⟪g,wave ha p 0⟫_ℂ‖^2)
      (‖⟪g,wave ha p 1⟫_ℂ‖^2 + ‖⟪g,wave ha p 2⟫_ℂ‖^2 + ‖⟪g,wave ha p 3⟫_ℂ‖^2)) := by
  simpa only [energy,wave_first,wave_second,wave_third] using
    curve g (wave_width ha p) (wave_centered ha p)

end Strichartz.Free.Six
