module

public import Strichartz.SmoothDirect
import all Strichartz.SmoothDirect
public import Strichartz.SmoothSimpleComparison
import all Strichartz.SmoothSimpleComparison

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Concentration on the leading Schmidt product

The weight is strictly greater than 25/34. The next threshold, 19/25,
requires only the centered estimate on the shorter remaining interval.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Strichartz.Free
open Lens Variational SmoothMax
namespace Decomposition
variable {F : H} {ι : Type} [Countable ι] (d : Decomposition F ι) {n : ℕ}

theorem direct_weight (h : LateMaximum n F) : 25/34 < d.first^2 ∧ d.t < 3/5 := by
  have ht : 0 ≤ d.t := div_nonneg (Real.sqrt_nonneg _) d.first_pos.le
  have hw : 0 < 1+d.t^2 := by positivity
  suffices hsmall : d.t < 3/5 by
    refine ⟨?_,hsmall⟩
    have hp := (sq_lt_sq₀ ht (by norm_num : (0:ℝ) ≤ 3/5)).mpr hsmall
    by_contra! hl
    linarith only [d.scale_id,hp,mul_le_mul_of_nonneg_right hl hw.le]
  by_contra! ht₀
  have hl : d.first^2 ≤ 19/25 := by
    by_contra! hl
    linarith only [ht₀,d.small_ratio hl]
  haveI : Nonempty ι := by
    by_contra! hi
    have hh := d.tail_mass.unique hasSum_empty
    linarith only [hh,hl]
  have ht' := (d.interval_of_small h hl).2
  have hr := d.pair_at_max h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have hz := mul_le_mul_of_nonneg_right (hr.z_strong hl).le (sq_nonneg d.fourthRatio)
  have hd : d.headPlane ≤ 1-42/31*d.t^2*d.mixedPlane-11/31*(d.t^2*d.mixedPlane)^2 := by
    linarith only [hr.D_eq,hr.remainder,hz]
  let y := Schmidt.w d.t ^ ((3:ℝ)⁻¹)
  have hy : 0 < y := Real.rpow_pos_of_pos hw _
  have he : y^3 = Schmidt.w d.t := by
    simpa [y,Schmidt.w] using Real.rpow_inv_natCast_pow (n := 3) hw.le (by decide)
  exact (d.direct_inequality h hy he).not_ge
    (Schmidt.simple_comparison ht₀ ht' hr.x_nonneg d.mixedPlane_half he hd).le

theorem remaining_interval (h : LateMaximum n F) :
    (19/25 < d.first^2 ∧ d.t < 281/500) ∨
    (25/34 < d.first^2 ∧ d.first^2 ≤ 19/25 ∧ 14/25 ≤ d.t ∧ d.t < 3/5 ∧
      value J * Schmidt.middle d.headPlane d.mixedPlane <
        17/10*J d.G + Schmidt.cross volume (U d.G) (U d.R)) := by
  by_cases hl : 19/25 < d.first^2
  · exact Or.inl ⟨hl,d.small_ratio hl⟩
  have he := d.direct_weight h
  refine Or.inr ⟨he.1,le_of_not_gt hl,(d.interval_of_small h (le_of_not_gt hl)).1,he.2,?_⟩
  exact lt_of_not_ge fun hx => hl (d.center_only h hx).1

end Decomposition

theorem optimal_sequence :
    ∃ f : ℕ → H, (∀ n, Maximizer J (A n) (f n) ∧ OptimalPlane (f n)) ∧
      Tendsto (fun n => J (f n)) atTop (𝓝 (value J)) ∧
      ∀ᶠ n in atTop, ∀ (ι : Type) [Countable ι] (d : Decomposition (f n) ι),
        25/34 < d.first^2 ∧ d.t < 3/5 ∧ 29/40 < d.headPlane := by
  choose f hm ho using exists_optimal
  refine ⟨f,fun n => ⟨hm n,ho n⟩,(limits hm).2.2.2,?_⟩
  filter_upwards [late_maxima hm ho] with n h
  intro ι hi d
  have h₁ := d.direct_weight h
  exact ⟨h₁.1,h₁.2,(d.late_concentration h).2.2⟩

end Strichartz.Free
