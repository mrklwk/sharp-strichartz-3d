module

public import Strichartz.MedBin
import all Strichartz.MedBin
public import Strichartz.MedPerturb
import all Strichartz.MedPerturb

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Entrywise verification of the scaled matrix. The candidate root
can be proposed in any manner. Integer comparisons on the square
and on the sign are sufficient. -/
noncomputable section
namespace Strichartz.Med
open Free.Stability.Hermite Finset Real

theorem near_of_sq {x y : ℝ} (hs : 0 ≤ y*x) (hl : |y| * |y| ≤ x^2)
    (hu : x^2 < (|y|+1)*(|y|+1)) : (x-y)^2 ≤ 1 := by
  have h1 : |y| ≤ |x| := by
    rw [← sq] at hl
    exact le_of_sq_le_sq (hl.trans_eq (sq_abs x).symm) (abs_nonneg _)
  have h2 : |x| ≤ |y|+1 := by
    rw [← sq] at hu
    exact le_of_sq_le_sq ((sq_abs x).trans_le hu.le) (by positivity)
  have he : (x-y)^2 = (|x|-|y|)^2 := by
    rw [sub_sq,sub_sq,sq_abs,sq_abs,mul_assoc 2 |x| _,← abs_mul,
      abs_of_nonneg (mul_comm y x ▸ hs : 0 ≤ x*y)]
    ring
  rw [he]
  exact le_trans (pow_le_pow_left₀ (sub_nonneg.mpr h1) (by linarith only [h2] : |x|-|y| ≤ 1) 2)
    (by norm_num)

theorem approx_le {c d : ℕ} {k : ℤ} {z : Int64} (hd : 0 < d)
    (h : approx c d k z = true) {x : ℝ}
    (he : x^2 * d = (scale:ℝ)^2 * c * (k:ℝ)^2)
    (hs : 0 ≤ (z.toInt:ℝ)*k → 0 ≤ (z.toInt:ℝ)*x) :
    (x - z.toInt)^2 ≤ 1 := by
  simp only [approx,decide_eq_true_eq] at h
  have hl := (Nat.le_div_iff_mul_le hd).mp h.1
  have hu := (Nat.div_lt_iff_lt_mul hd).mp h.2.1
  have hl' := (Nat.cast_le (α:=ℝ)).mpr hl
  have hu' := (Nat.cast_lt (α:=ℝ)).mpr hu
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs,sq_abs] at hl' hu'
  rw [← he] at hl' hu'
  exact near_of_sq (hs (by exact_mod_cast h.2.2))
    (le_of_mul_le_mul_right hl' (by exact_mod_cast hd))
    (lt_of_mul_lt_mul_right hu' (Nat.cast_nonneg _))

variable (N a b : ℕ) (w : Mat)

theorem A_eq (i : Index) (r : ℕ) :
    A a b w i r =
    scale * √(delta (w i.1 i.2):ℝ) * Medium.B a b i * Medium.P a b i r /
      (√mass * Medium.D a b r) := by
  unfold A Medium.B Medium.P Medium.D Z R
  ring

theorem A_near (i : Index) (r : ℕ) (hr : r ∈ cols a b) (z : Int64)
    (h : approx (coeffC (bin N) a b w i.1 i.2) (coeffD (bin N) a b r)
      (coeffK (bin N) a b r i.1 i.2) z = true) :
    (A a b w i r - z.toInt)^2 ≤ 1 := by
  have hp := Medium.D_pos a b r hr
  have hm : 0 < (mass:ℝ) := by norm_num [mass]
  have hd : (coeffD (bin N) a b r:ℝ) = mass * Medium.D a b r ^ 2 := by
    rw [Medium.D_sq,coeffD,binC]
    push_cast
    ring
  have hc : (coeffC (bin N) a b w i.1 i.2:ℝ) =
      delta (w i.1 i.2) * Medium.B a b i ^ 2 := by
    rw [Medium.B_sq,coeffC,binC]
    push_cast
    ring
  have hk : (coeffK (bin N) a b r i.1 i.2:ℝ) = Medium.P a b i r := by
    rw [coeffK,Int.cast_mul,binK,binK]
    rfl
  have hd' : 0 < coeffD (bin N) a b r :=
    (Nat.cast_pos (α:=ℝ)).mp (by rw [hd]; positivity)
  apply approx_le hd' h
  · rw [hd,hc,hk,A_eq,div_pow,mul_pow (√(mass:ℝ)),sq_sqrt hm.le,
      div_mul_cancel₀ _ (by positivity)]
    simp only [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    ring
  · rw [hk,A_eq]
    intro hs
    rw [← mul_div_assoc,mul_left_comm _ _ (Medium.P a b i r)]
    unfold Medium.B
    positivity

end Strichartz.Med
