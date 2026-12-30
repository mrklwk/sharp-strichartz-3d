module

public import Strichartz.PacketNormal
import all Strichartz.PacketNormal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Coordinate contractions for Gaussian packet moments -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Frame

theorem sum_X_mul (x y : R3) : ∑ i, X (e i) x * X (e i) y = X x y := by
  have h (u v : ℝ) : ⟪u,v⟫_ℝ = v*u := rfl
  simp [X, e, coord, Ix, Fin.sum_univ_succ, WithLp.prod_inner_apply, h]
  ring

theorem sum_X_sq (x : R3) : ∑ i, X (e i) x ^ 2 = sq x := by
  simp only [pow_two, sum_X_mul]
  rw [X,real_inner_self_eq_norm_sq,Complex.ofReal_pow,sq]

theorem sq_e (i : Ix) : sq (e i) = 1 := by
  fin_cases i <;> simp [e, sq, coord, WithLp.prod_norm_eq_of_L2]

theorem X_symm (x y : R3) : X x y = X y x := by
  rw [X, X, real_inner_comm]

theorem X_add (x y z : R3) : X (x+y) z = X x z + X y z := by
  simp only [X, inner_add_left, Complex.ofReal_add]

theorem X_sub (x y z : R3) : X (x-y) z = X x z - X y z := by
  simp only [X, inner_sub_left, Complex.ofReal_sub]

theorem sq_add_X (x y : R3) : sq (x+y) = sq x + 2*X x y + sq y := by
  simp only [sq, ← Complex.ofReal_pow, norm_add_sq_real, X]
  push_cast
  ring

theorem sq_sub_X (x y : R3) : sq (x-y) = sq x - 2*X x y + sq y := by
  simp only [sq, ← Complex.ofReal_pow, norm_sub_sq_real, X]
  push_cast
  ring

end Strichartz.Free.Gauss.Frame
