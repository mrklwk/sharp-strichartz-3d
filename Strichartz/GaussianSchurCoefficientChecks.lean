module

public import Strichartz.GaussianSchurCoefficient00
import all Strichartz.GaussianSchurCoefficient00
public import Strichartz.GaussianSchurCoefficient01
import all Strichartz.GaussianSchurCoefficient01
public import Strichartz.GaussianSchurCoefficient02
import all Strichartz.GaussianSchurCoefficient02
public import Strichartz.GaussianSchurCoefficient03
import all Strichartz.GaussianSchurCoefficient03
public import Strichartz.GaussianSchurCoefficient04
import all Strichartz.GaussianSchurCoefficient04
public import Strichartz.GaussianSchurCoefficient05
import all Strichartz.GaussianSchurCoefficient05
public import Strichartz.GaussianSchurCoefficient06
import all Strichartz.GaussianSchurCoefficient06
public import Strichartz.GaussianSchurCoefficient07
import all Strichartz.GaussianSchurCoefficient07
public import Strichartz.GaussianSchurCoefficient08
import all Strichartz.GaussianSchurCoefficient08
public import Strichartz.GaussianSchurCoefficient09
import all Strichartz.GaussianSchurCoefficient09
public import Strichartz.GaussianSchurCoefficient10
import all Strichartz.GaussianSchurCoefficient10
public import Strichartz.GaussianSchurCoefficient11
import all Strichartz.GaussianSchurCoefficient11
public import Strichartz.GaussianSchurCoefficient12
import all Strichartz.GaussianSchurCoefficient12
public import Strichartz.GaussianSchurCoefficient13
import all Strichartz.GaussianSchurCoefficient13
public import Strichartz.GaussianSchurCoefficient14
import all Strichartz.GaussianSchurCoefficient14
public import Strichartz.GaussianSchurCoefficient15
import all Strichartz.GaussianSchurCoefficient15
public import Strichartz.GaussianSchurCoefficient16
import all Strichartz.GaussianSchurCoefficient16

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.GaussianMoments.SchurTree

theorem coefficient_checks (j : ℕ) (hj : j ≤ 512) : coefficientCheck j = true := by
  have hd : j/32 < 17 := by omega
  have hr : j%32 < 32 := Nat.mod_lt _ (by norm_num)
  interval_cases he : j/32
  · have h := List.all_eq_true.mp coefficient_check_00 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_01 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_02 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_03 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_04 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_05 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_06 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_07 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_08 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_09 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_10 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_11 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_12 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_13 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_14 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_15 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega
  · have h := List.all_eq_true.mp coefficient_check_16 (j%32)
      (List.mem_range.mpr (by omega))
    convert h using 2 <;> omega

theorem coefficient_rational (j : ℕ) (hj : j ≤ 512) :
    (m j:ℚ)/coefficientDenominator = elevatedRational evenCoefficient j ∧
    (c j:ℚ)/coefficientDenominator = elevatedRational correctionCoefficient j :=
  of_decide_eq_true (coefficient_checks j hj)

end Strichartz.GaussianMoments.SchurTree
