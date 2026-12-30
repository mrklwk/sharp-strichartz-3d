module

public import Strichartz.LeaderSlice
import all Strichartz.LeaderSlice

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Global bounds for the normalized Schmidt remainder and leading product -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens Variational SmoothMax
namespace Center

theorem C_cube : C^3*(32*√3) = 1 := by
  unfold C
  rw [inv_pow,mul_pow,c_cube,← pow_mul,pow_mul' a 2 3,a_cube]
  have h : 0 < √3 := by positivity
  field_simp
  ring

theorem C_le : C ≤ 112867/100000 * value J := by
  have hk := law.value_pos
  apply (pow_le_pow_iff_left₀ C_pos.le (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 32*√3 by positivity)
  rw [C_cube,mul_pow]
  linarith only [gaussian_coefficient]

theorem C_line_le : C * (2*√3) ≤ 112867/100000*(805/1000) := by
  have hc := C_pos
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  have h : (2*√3:ℝ)^3 = 24*√3 := by
    rw [mul_pow,pow_succ (√3) 2,Real.sq_sqrt (by norm_num)]
    ring
  rw [mul_pow,h]
  linarith only [C_cube]

theorem finish {X x p q M z S : ℝ} (hp : p ≤ X) (hq : q ≤ x) (hm : M ≤ 1)
    (hz : z ≤ value J) (hX : 0 ≤ X) (hx : 0 ≤ x)
    (he : 3*S ≤ C*(3397/1000*p + 516/10000*q + 7047/10000*M +
      9987/10000*((2*√3)*z))) : S ≤ value J * Schmidt.middle X x := by
  have hc := C_pos
  have hk := law.value_pos
  unfold Schmidt.middle
  linarith only [he,mul_le_mul_of_nonneg_left hp hc.le,mul_le_mul_of_nonneg_left hq hc.le,
    mul_le_mul_of_nonneg_left hm hc.le, mul_le_mul_of_nonneg_left hz
      (show 0 ≤ C*(2*√3) by positivity),
    mul_le_mul_of_nonneg_right C_le hX,mul_le_mul_of_nonneg_right C_le hx,C_le,
    mul_le_mul_of_nonneg_right C_line_le hk.le]

theorem deriv_integrable (G R : H) : Integrable (fun z => deriv (U G z) (U R z)) := by
  apply euler_integrable
  intro b
  have hl := linear_U 1 b G R
  rw [one_smul] at hl
  refine (finite (G + b • R)).congr ?_
  filter_upwards [hl] with z hz
  exact congrArg density (hz.trans (congrArg (· + b • U R z) (one_smul ℝ (U G z))))

end Center
namespace Decomposition

variable {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem remainder_plane :
    Integrable (fun z => d.planeDensity (z.1,z.2.1) * ‖U d.R z‖^2) ∧
    (∫ z, d.planeDensity (z.1,z.2.1) * ‖U d.R z‖^2) ≤ d.mixedPlane := by
  obtain ⟨c,hc,hs,hp,-⟩ := d.weighted_series 0
  simp only [zero_smul,zero_add,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at hp hs
  obtain ⟨hi,he⟩ := d.plane_weighted hc hs hp
  have ht : 0 < d.t^2 := pow_pos (div_pos d.tail_pos d.first_pos) _
  have hw := linear_U d.t 0 d.R d.R
  rw [zero_smul,add_zero] at hw
  have hh : (fun z => d.planeDensity (z.1,z.2.1) * ‖U (d.t • d.R) z‖^2) =ᵐ[volume]
      (fun z => d.t^2 * (d.planeDensity (z.1,z.2.1) * ‖U d.R z‖^2)) := by
    filter_upwards [hw] with z hz
    erw [hz,zero_smul,add_zero,Complex.real_smul,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
    ring
  rw [integral_congr_ae hh,integral_const_mul] at he
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr ht.ne') _).mp
    (hi.congr hh),le_of_mul_le_mul_left he ht⟩

end Decomposition
end Strichartz.Free
