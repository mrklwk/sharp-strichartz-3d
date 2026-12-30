module

public import Strichartz.RadialLineTangent
import all Strichartz.RadialLineTangent
public import Strichartz.ArcCombine
import all Strichartz.ArcCombine

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact Gaussian normalizations of the sixth and degree-ten line
moments, and their resulting physical disk tangents. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Lens

variable {a : ℂ} (ha : 0<a.re)

theorem groundMoment_sixth : (2*√3)*groundMoment ha 6=2*a.re/π := by
  rw [groundMoment_eq ha (by norm_num : (0:ℝ)<6)]
  norm_num only [show (2-(6:ℝ))=-(4:ℝ) by norm_num,show (2/(6:ℝ))=1/3 by norm_num]
  rw [Real.rpow_neg (norm_nonneg _),show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    packet_norm_four ha,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]
  have hs : √(3:ℝ)≠0 := by positivity
  field_simp

theorem groundMoment_tenth : groundMoment ha (10/3)^3=constant*(2*a.re/π) := by
  rw [groundMoment_eq ha (by norm_num : (0:ℝ)<10/3),mul_pow,
    ←Real.rpow_mul_natCast (norm_nonneg _)]
  norm_num only [show (2-(10/3:ℝ))*(3:ℕ)=-(4:ℝ) by norm_num,
    show (2/(10/3:ℝ))=3/5 by norm_num]
  rw [Real.rpow_neg (norm_nonneg _),show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    packet_norm_four ha,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3/5)]
  norm_num only [show (1/2:ℝ)*(3:ℕ)=3/2 by norm_num]
  rw [constant]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem sixth_tangent (u : LineH)
    (hu : Integrable (fun x : ℝ => ‖u x‖^6)) :
    (2*a.re/π)*(6*(⟪u,disk ha (powerRadius_range (by norm_num : (2:ℝ)<6))⟫_ℂ).re-5)≤
      (2*√3)*∫x : ℝ,‖u x‖^6 := by
  have hu' : Integrable (fun x : ℝ => ‖u x‖^(6:ℝ)) := by simpa using hu
  have ht := mul_le_mul_of_nonneg_left (power_tangent u ha (by norm_num : (2:ℝ)<6) hu')
    (show 0≤2*√(3:ℝ) by positivity)
  rw [←mul_assoc,groundMoment_sixth ha] at ht
  norm_num at ht ⊢
  exact ht

theorem tenth_tangent (u : LineH)
    (hu : Integrable (fun x : ℝ => ‖u x‖^(10/3:ℝ))) :
    (2*a.re/π)*(10*(⟪u,disk ha (powerRadius_range (by norm_num : (2:ℝ)<10/3))⟫_ℂ).re-9)≤
      (∫x : ℝ,‖u x‖^(10/3:ℝ))^3/constant := by
  have ht := div_le_div_of_nonneg_right
    (power_cube_tangent u ha (by norm_num : (2:ℝ)<10/3) hu) constant_pos.le
  rw [groundMoment_tenth ha] at ht
  norm_num only [show (3:ℝ)*(10/3)=10 by norm_num,show (3:ℝ)*(10/3)-1=9 by norm_num] at ht
  have hh (x : ℝ) : (constant*(2*a.re/π)*x)/constant=(2*a.re/π)*x := by
    field_simp [constant_pos.ne']
  rw [hh] at ht
  exact ht

end Strichartz.Free.Stability.SixProbe.RadialLine
