module

public import Strichartz.SmoothLate
import all Strichartz.SmoothLate
public import Strichartz.SmoothComparison
import all Strichartz.SmoothComparison
public import Strichartz.SmoothFreeProduct
import all Strichartz.SmoothFreeProduct

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Reduction of the 0.76 bound to two explicit spacetime estimates

All spacetime terms refer to the unsmoothed free evolution. The upper
bounds use the full supremum, so no division by the Gaussian value is
needed. The conclusion is a disjunction about actual L² vectors.
-/
noncomputable section
open MeasureTheory Real Filter
namespace Strichartz.Free
open Lens Variational SmoothMax
namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι) {n : ℕ}

/-- The two estimates required in the intermediate range of the leading weight. -/
def centerEstimate : Prop :=
  17/10*J d.G + Schmidt.cross volume (U d.G) (U d.R) ≤
    value J * Schmidt.middle d.headPlane d.mixedPlane

def quadraticEstimate : Prop :=
  Schmidt.quad volume (U d.G) (U d.R) d.t ≤
    value J * Schmidt.last d.t d.headPlane d.mixedPlane

theorem scale_id : d.first^2*(1+d.t^2) = 1 := by
  have hp := d.first_pos
  rw [d.tail_ratio_sq]
  field_simp
  ring

theorem small_ratio (hl : 19/25 < d.first^2) : d.t < 281/500 := by
  have ht : 0 ≤ d.t := div_nonneg (Real.sqrt_nonneg _) d.first_pos.le
  have hw : 0 < 1+d.t^2 := by positivity
  apply (sq_lt_sq₀ ht (by norm_num : (0:ℝ) ≤ 281/500)).mp
  linarith only [mul_lt_mul_of_pos_right hl hw,d.scale_id]

variable [Countable ι]

theorem interval_of_small (h : LateMaximum n F) (hl : d.first^2 ≤ 19/25) :
    14/25 ≤ d.t ∧ d.t ≤ 23/25 := by
  have ht : 0 ≤ d.t := div_nonneg (Real.sqrt_nonneg _) d.first_pos.le
  have hw : 0 < 1+d.t^2 := by positivity
  constructor
  · by_contra! hc
    have he := (sq_lt_sq₀ ht (by norm_num : (0:ℝ) ≤ 14/25)).mpr hc
    linarith only [he,d.scale_id,mul_le_mul_of_nonneg_right hl hw.le]
  · by_contra! hc
    have he := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 23/25) ht).mpr hc
    linarith only [he,d.scale_id,mul_lt_mul_of_pos_right (d.late_concentration h).1 hw]

theorem leading_dichotomy (h : LateMaximum n F) :
    (19/25 < d.first^2 ∧ d.t < 281/500) ∨
    (14/25 ≤ d.t ∧ d.t ≤ 23/25 ∧ (¬d.centerEstimate ∨ ¬d.quadraticEstimate)) := by
  by_cases hl : 19/25 < d.first^2
  · exact Or.inl ⟨hl,d.small_ratio hl⟩
  obtain ⟨ht,ht'⟩ := d.interval_of_small h (le_of_not_gt hl)
  haveI : Nonempty ι := by
    by_contra! he
    have hh := d.tail_mass.unique hasSum_empty
    linarith only [hh,hl]
  refine Or.inr ⟨ht,ht',?_⟩
  by_contra! he
  obtain ⟨hm,hq⟩ := he
  unfold centerEstimate at hm
  unfold quadraticEstimate at hq
  have hr := d.pair_at_max h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have hd := (d.deficit_at_max h.1 h.2.1 h.2.2.1 h.2.2.2.1).2.2 (le_of_not_gt hl)
  let y := Schmidt.w d.t ^ ((3:ℝ)⁻¹)
  have hw : 0 < Schmidt.w d.t := by unfold Schmidt.w; positivity
  have hy : 0 < y := Real.rpow_pos_of_pos hw _
  have hy' : y^3 = Schmidt.w d.t := by
    simpa [y] using Real.rpow_inv_natCast_pow (n := 3) hw.le (by decide)
  obtain ⟨hp,hc⟩ := Schmidt.interval_margin ht ht' hr.x_nonneg d.mixedPlane_half hy'
    (X := d.headPlane) hd.2
  have ha : 0 ≤ Schmidt.A d.t := by
    have ht₀ : 0 ≤ d.t := by linarith
    have hr' : 0 ≤ Schmidt.R d.t := by
      unfold Schmidt.R Schmidt.w
      nlinarith only [ht',ht₀]
    have hj : 0 ≤ 1-Schmidt.j d.t := by unfold Schmidt.j; linarith only [ht']
    unfold Schmidt.A
    positivity
  have hlow := d.late_signed h hy hy'
  rw [d.free_split] at hlow
  have hprod := mul_le_mul_of_nonneg_left (law.le_value d.G_unit) hp.le
  have hmid := mul_le_mul_of_nonneg_left hm ha
  have hupper := mul_lt_mul_of_pos_left hc law.value_pos
  linarith only [hlow,hprod,hmid,hq,hupper]

end Decomposition
end Strichartz.Free
