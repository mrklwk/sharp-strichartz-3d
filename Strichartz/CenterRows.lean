module

public import Strichartz.CenterCoefficients
import all Strichartz.CenterCoefficients

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! All three centering rows. Only homogeneous polynomials of degree five
are needed, on two intervals in the ratio of the two positive variables. -/
noncomputable section
namespace Strichartz.Free.Center.Coefficients

def firstRow : Coefficients := ⟨17/10,16985/10000,258/10000,7047/10000,9987/10000⟩
def secondRow : Coefficients := ⟨7/4,17421/10000,222/10000,7020/10000,10641/10000⟩
def thirdRow : Coefficients := ⟨31/20,15551/10000,250/10000,7850/10000,7554/10000⟩

set_option maxHeartbeats 2000000 in
theorem firstRow_valid : firstRow.Valid := by
  refine ⟨by norm_num [firstRow],by norm_num [firstRow],by norm_num [firstRow],
    by norm_num [firstRow],by norm_num [firstRow],by norm_num [firstRow,b],?_⟩
  intro u B hu hB
  by_cases hl : u ≤ 3/10*B
  · left
    unfold W K b firstRow
    norm_num only
    linarith only [mul_nonneg hu (sub_nonneg.mpr hl),
      mul_nonneg hB (sub_nonneg.mpr hl),mul_nonneg hu hB,sq_nonneg B]
  right
  have hlo : 0 ≤ u-3/10*B := by linarith only [hl]
  by_cases hh : u ≤ 4/5*B
  · have hhi : 0 ≤ 4/5*B-u := sub_nonneg.mpr hh
    unfold W K b firstRow
    norm_num only
    linarith only [pow_nonneg hlo 5,mul_nonneg (pow_nonneg hlo 4) hhi,
      mul_nonneg (pow_nonneg hlo 3) (pow_nonneg hhi 2),
      mul_nonneg (pow_nonneg hlo 2) (pow_nonneg hhi 3),
      mul_nonneg hlo (pow_nonneg hhi 4),pow_nonneg hhi 5]
  · have hx : 0 ≤ u-4/5*B := by linarith only [hh]
    unfold W K b firstRow
    norm_num only
    linarith only [pow_nonneg hx 5,mul_nonneg (pow_nonneg hx 4) hB,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hB 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hB 3),
      mul_nonneg hx (pow_nonneg hB 4),pow_nonneg hB 5]

set_option maxHeartbeats 2000000 in
theorem secondRow_valid : secondRow.Valid := by
  refine ⟨by norm_num [secondRow],by norm_num [secondRow],by norm_num [secondRow],
    by norm_num [secondRow],by norm_num [secondRow],by norm_num [secondRow,b],?_⟩
  intro u B hu hB
  by_cases hl : u ≤ 3/10*B
  · left
    unfold W K b secondRow
    norm_num only
    linarith only [mul_nonneg hu (sub_nonneg.mpr hl),
      mul_nonneg hB (sub_nonneg.mpr hl),mul_nonneg hu hB,sq_nonneg B]
  right
  have hlo : 0 ≤ u-3/10*B := by linarith only [hl]
  by_cases hh : u ≤ 6/5*B
  · have hhi : 0 ≤ 6/5*B-u := sub_nonneg.mpr hh
    unfold W K b secondRow
    norm_num only
    linarith only [pow_nonneg hlo 5,mul_nonneg (pow_nonneg hlo 4) hhi,
      mul_nonneg (pow_nonneg hlo 3) (pow_nonneg hhi 2),
      mul_nonneg (pow_nonneg hlo 2) (pow_nonneg hhi 3),
      mul_nonneg hlo (pow_nonneg hhi 4),pow_nonneg hhi 5]
  · have hx : 0 ≤ u-6/5*B := by linarith only [hh]
    unfold W K b secondRow
    norm_num only
    linarith only [pow_nonneg hx 5,mul_nonneg (pow_nonneg hx 4) hB,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hB 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hB 3),
      mul_nonneg hx (pow_nonneg hB 4),pow_nonneg hB 5]

set_option maxHeartbeats 2000000 in
theorem thirdRow_valid : thirdRow.Valid := by
  refine ⟨by norm_num [thirdRow],by norm_num [thirdRow],by norm_num [thirdRow],
    by norm_num [thirdRow],by norm_num [thirdRow],by norm_num [thirdRow,b],?_⟩
  intro u B hu hB
  by_cases hl : u ≤ 3/10*B
  · left
    unfold W K b thirdRow
    norm_num only
    linarith only [mul_nonneg hu (sub_nonneg.mpr hl),
      mul_nonneg hB (sub_nonneg.mpr hl),mul_nonneg hu hB,sq_nonneg B]
  right
  have hlo : 0 ≤ u-3/10*B := by linarith only [hl]
  by_cases hh : u ≤ 4/5*B
  · have hhi : 0 ≤ 4/5*B-u := sub_nonneg.mpr hh
    unfold W K b thirdRow
    norm_num only
    linarith only [pow_nonneg hlo 5,mul_nonneg (pow_nonneg hlo 4) hhi,
      mul_nonneg (pow_nonneg hlo 3) (pow_nonneg hhi 2),
      mul_nonneg (pow_nonneg hlo 2) (pow_nonneg hhi 3),
      mul_nonneg hlo (pow_nonneg hhi 4),pow_nonneg hhi 5]
  · have hx : 0 ≤ u-4/5*B := by linarith only [hh]
    unfold W K b thirdRow
    norm_num only
    linarith only [pow_nonneg hx 5,mul_nonneg (pow_nonneg hx 4) hB,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hB 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hB 3),
      mul_nonneg hx (pow_nonneg hB 4),pow_nonneg hB 5]

end Strichartz.Free.Center.Coefficients
