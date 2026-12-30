module

public import Strichartz.GaussianSchurTreeData
import all Strichartz.GaussianSchurTreeData
public import Strichartz.BernsteinElevation
import all Strichartz.BernsteinElevation
public import Strichartz.EvenMultiplierDiagonalFormula
import all Strichartz.EvenMultiplierDiagonalFormula
public import Strichartz.MultiplierTimeCancellation
import all Strichartz.MultiplierTimeCancellation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The literal certificate coefficients are identified with the
original degree-nine polynomials by exact rational equalities. -/
namespace Strichartz.GaussianMoments.SchurTree
open Finset

def fastChoose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem fast_choose_eq (n k : ℕ) : fastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def evenCoefficient : ℕ → ℚ
  | 0 => (1/400)
  | 1 => (1647/50000)
  | 2 => (118089/12500)
  | 3 => (-637329/5000)
  | 4 => (43029063/50000)
  | 5 => (-154063287/50000)
  | 6 => (618219/100)
  | 7 => (-173489139/25000)
  | 8 => (405970389/100000)
  | 9 => (-19250973/20000)
  | _ => 0

def correctionCoefficient : ℕ → ℚ
  | 0 => 0
  | 1 => (-80019/12500)
  | 2 => (51687/625)
  | 3 => (-13146987/25000)
  | 4 => (97726167/50000)
  | 5 => (-110686401/25000)
  | 6 => (155206359/25000)
  | 7 => (-131577741/25000)
  | 8 => (4943889/2000)
  | 9 => (-24691211/50000)
  | _ => 0

def elevatedRational (a : ℕ → ℚ) (j : ℕ) : ℚ :=
  ∑ k ∈ range 10, a k*(fastChoose j k:ℚ)/(fastChoose 512 k:ℚ)

def coefficientCheck (j : ℕ) : Bool := decide (
  (m j:ℚ)/coefficientDenominator = elevatedRational evenCoefficient j ∧
  (c j:ℚ)/coefficientDenominator = elevatedRational correctionCoefficient j)

end Strichartz.GaussianMoments.SchurTree
