module

public import Strichartz.RadialLineNorm
import all Strichartz.RadialLineNorm

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The normalized line disk is an actual unit Gaussian at the same
Cayley width as the planar test. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss Gauss.Line.Fock RadialWitness

theorem disk_norm_ne {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) : ‖disk ha hz‖≠0 := by
  intro he
  have hn := disk_norm_four ha hz
  rw [he,zero_pow (by norm_num)] at hn
  have hh : 0<1-‖z‖^2 := by nlinarith [norm_nonneg z]
  exact (inv_pos.mpr hh).ne' hn.symm

def normalized {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) : LineH :=
  (↑‖disk ha hz‖:ℂ)⁻¹ • disk ha hz

theorem normalized_norm {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    ‖normalized ha hz‖=1 := by
  rw [normalized,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (disk_norm_ne ha hz)]

theorem normalized_width {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    Width (diskWidth a z) (normalized ha hz) := by
  have hn : (↑‖disk ha hz‖:ℂ)≠0 := by exact_mod_cast disk_norm_ne ha hz
  have hp : (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)≠0 := by exact_mod_cast packet_ne ha 0
  have hb : conj (bridge a (diskWidth a z))≠0 := by
    simpa only [map_ne_zero] using bridge_ne ha (diskWidth_pos ha hz)
  refine ⟨normalized_norm ha hz,diskWidth_pos ha hz,
    (↑‖disk ha hz‖:ℂ)⁻¹*((↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)/conj (bridge a (diskWidth a z))),
    0,mul_ne_zero (inv_ne_zero hn) (div_ne_zero hp hb),?_⟩
  filter_upwards [Lp.coeFn_smul (↑‖disk ha hz‖:ℂ)⁻¹ (disk ha hz),disk_ae ha hz] with x hx hy
  rw [normalized,hx,Pi.smul_apply,smul_eq_mul,hy,_root_.zero_apply]
  simp only [Real.norm_eq_abs,←Complex.ofReal_pow,sq_abs,zero_sub]
  ring

theorem normalized_eq_sqrt {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    normalized ha hz=(√(√(1-‖z‖^2)):ℂ) • disk ha hz := by
  have he := congrArg Real.sqrt (disk_norm_sq ha hz)
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_inv] at he
  rw [normalized,he,←Complex.ofReal_inv,inv_inv]

/-- The quarter-power prefactor in the actual line test overlap. -/
theorem overlap_real_lower (g : LineH) {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    √(√(1-‖z‖^2))*(⟪g,disk ha hz⟫_ℂ).re≤‖⟪g,normalized ha hz⟫_ℂ‖ := by
  rw [normalized_eq_sqrt ha hz,inner_smul_right,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sqrt_nonneg _)

/-- A specified plane disk and this specified line disk have identical width. -/
theorem common_test_pair {p : PlaneH} {a z : ℂ} {y : Plane₂}
    (hp : Width a p) (hc : centered p a.re y) (hz : ‖z‖<1) :
    Width (diskWidth a z) (RadialWitness.normalized p a.re y z) ∧
    Width (diskWidth a z) (normalized hp.2.1 hz) ∧
    Gaussian (separatedInput (RadialWitness.normalized p a.re y z) (normalized hp.2.1 hz)) := by
  have hP : Width (diskWidth a z) (RadialWitness.normalized p a.re y z) :=
    RadialWitness.normalized_width hp hc hz
  have hL := normalized_width hp.2.1 hz
  exact ⟨hP,hL,hP.product hL⟩

end Strichartz.Free.Stability.SixProbe.RadialLine
