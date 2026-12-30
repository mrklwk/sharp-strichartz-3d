module

public import Strichartz.PacketQuadratic
import all Strichartz.PacketQuadratic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import all Mathlib.Analysis.Convex.SpecificFunctions.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Direct local comparison of the two spacetime integrals -/
noncomputable section
open Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

variable {f g : H} {c s : ℝ}

theorem Closest.second_bound (a : Closest f g c s) :
    second f g c ≤ 4656/10000*s*constant := by
  have h := quadratic a.gauss a.orthogonal
  rwa [(res_moments f g c).1,a.res_norm] at h

theorem Closest.third_bound (a : Closest f g c s) (hs : 0 < s) :
    |third f g c| ≤ √s*s*constant :=
  cubic_of_second a.unit a.gauss a.real_ip a.scale hs a.second_bound

theorem small_remainder (a : Closest f g c s) (hu : s ≤ 1/256) :
    J (res f g c) ≤ 115/4000*s*constant := by
  have h₀ := a.nonneg
  have hn := a.res_norm
  have hpow : ‖res f g c‖^(10/3:ℝ) = s * s^(2/3:ℝ) := by
    rw [← hn,← Real.rpow_natCast_mul (norm_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_add_of_nonneg (norm_nonneg _) (by positivity) (by positivity)]
    norm_num
  have ht : s^(2/3:ℝ) ≤ 1/40 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast h₀,show (2/3:ℝ)*↑(3:ℕ)=↑(2:ℕ) by norm_num,Real.rpow_natCast]
    exact (pow_le_pow_left₀ h₀ hu 2).trans (by norm_num)
  have hv := law.bound (res f g c)
  rw [hpow] at hv
  have hp := constant_pos
  refine hv.trans ?_
  have he := mul_le_mul (mul_le_mul_of_nonneg_left ht h₀) coarse_value law.value_pos.le
    (by positivity)
  convert he using 1
  ring

theorem scale_lower (hs : 0 ≤ s) :
    1 + 5/3 * s ≤ (1+s)*(1+s)^(2/3:ℝ) := by
  rw [← Real.rpow_one (1+s),← Real.rpow_mul (by positivity : 0 ≤ 1+s) 1 (2/3:ℝ),
    ← Real.rpow_add (by positivity : 0 < 1+s)]
  norm_num
  exact one_add_mul_self_le_rpow_one_add (by linarith) (by norm_num)

theorem direct_drop (a : Closest f g c s) (hs : 0 < s) (hu : s ≤ 1/256)
    (hi : (1+s)*(1+s)^(2/3:ℝ)*J f ≤ constant + 3*second f g c +
      8/3*third f g c + 8/3*J (res f g c)) :
    J f < constant := by
  have hp := constant_pos
  have hr : √s ≤ 1/16 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,hu.trans (by norm_num)⟩
  have hb := ((le_abs_self _).trans (a.third_bound hs)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hs.le) hp.le)
  by_contra! hn
  have hl := mul_le_mul (scale_lower hs.le) hn hp.le (by positivity)
  linarith only [hi,hl,a.second_bound,hb,small_remainder a hu,mul_pos hs hp]

end Strichartz.Free.Gauss
