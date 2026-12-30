module

public import Strichartz.RadialWitnessDiskCoeff
import all Strichartz.RadialWitnessDiskCoeff
public import Strichartz.RadialWitnessSeriesCore
import all Strichartz.RadialWitnessSeriesCore

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The genuine convergent planar radial generating series

Both sides are the physical objects constructed previously. The proof
uses exact Laguerre coefficients, orthonormality and norm saturation. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness

theorem disk_hasSum {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) {z : ℂ} (hz : ‖z‖<1) :
    HasSum (fun n : ℕ => z^n • radialMode p r y n) (disk p r y z) :=
  geometric_orthonormal_series (radialMode_orthonormal h hr) hz
    (fun n => disk_coefficient h hr hz n) (disk_norm_sq h hr hz)

/-- Pairing with arbitrary physical data commutes with the actual vector series. -/
theorem disk_overlap_hasSum (g : PlaneH) {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) {z : ℂ} (hz : ‖z‖<1) :
    HasSum (fun n : ℕ => ⟪g,radialMode p r y n⟫_ℂ*z^n) ⟪g,disk p r y z⟫_ℂ := by
  have hs := (disk_hasSum h hr hz).mapL (innerSL ℂ g)
  simpa only [innerSL_apply_apply,inner_smul_right,mul_comm] using hs

theorem disk_overlap_real_hasSum (g : PlaneH) {p : PlaneH} {r z : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) (hz : |z|<1) :
    HasSum (fun n : ℕ => (⟪g,radialMode p r y n⟫_ℂ).re*z^n)
      (⟪g,disk p r y (z:ℂ)⟫_ℂ).re := by
  have hs := (disk_overlap_hasSum g h hr (z := (z:ℂ)) (by simpa using hz)).mapL Complex.reCLM
  simpa only [Complex.reCLM_apply,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using hs

/-- The Gaussian test overlap inequality now contains the actual convergent
radial series, not an assumed expansion. -/
theorem gaussian_test_series_lower (g : PlaneH) {p : PlaneH} {r x : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) (hx : |x|<1) :
    √(1-x^2) * (∑' n : ℕ, (⟪g,radialMode p r y n⟫_ℂ).re*x^n) ≤
      ‖⟪g,normalized p r y (x:ℂ)⟫_ℂ‖ := by
  rw [(disk_overlap_real_hasSum g h hr hx).tsum_eq]
  convert overlap_real_lower g h hr (z := (x:ℂ)) (by simpa using hx) using 1
  simp [Real.norm_eq_abs,sq_abs]

end Strichartz.Free.Stability.SixProbe.RadialWitness
