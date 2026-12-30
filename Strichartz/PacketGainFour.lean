module

public import Strichartz.PacketEnergy
import all Strichartz.PacketEnergy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A fourth-order trace inequality from nine real solid harmonics -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Tensor

private def u (x : R3) := xyz x 0
private def v (x : R3) := xyz x 1
private def z (x : R3) := xyz x 2
private def r (x : R3) := u x ^ 2 + v x ^ 2 + z x ^ 2

private def h0 (x : R3) := 35*z x^4 - 30*z x^2*r x + 3*r x^2
private def h1 (x : R3) := z x * (7*z x^2 - 3*r x)
private def h2 (x : R3) := 7*z x^2 - r x
private def h3 (p q : R3 → ℝ) (x : R3) := z x * (p x^3 - 3*p x*q x^2)
private def h4 (x : R3) := u x^4 - 6*u x^2*v x^2 + v x^4
private def k4 (x : R3) := 4*u x*v x*(u x^2-v x^2)

def quartic (x y : R3) := 35*⟪x,y⟫_ℝ^4 - 30*(‖x‖^2*‖y‖^2*⟪x,y⟫_ℝ^2) +
    3*((‖x‖^2)^2*(‖y‖^2)^2)

private theorem radius (x : R3) : ‖x‖^2 = r x := by
  rw [← real_inner_self_eq_norm_sq, ← dot]
  simp [r,u,v,z,Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 2800000 in
theorem quartic_pos : pos quartic := by
  let f := fun x => u x*h1 x
  let g := fun x => v x*h1 x
  let p := fun x => (u x^2-v x^2)*h2 x
  let q := fun x => 2*u x*v x*h2 x
  have h := (((((rankone h0).scale (by norm_num : (0:ℝ) ≤ 1/8)).add
    (((rankone f).add (rankone g)).scale (by norm_num : (0:ℝ) ≤ 5))).add
    (((rankone p).add (rankone q)).scale (by norm_num : (0:ℝ) ≤ 5/2))).add
    (((rankone (h3 u v)).add (rankone (h3 v u))).scale (by norm_num : (0:ℝ) ≤ 35))).add
    (((rankone h4).add (rankone k4)).scale (by norm_num : (0:ℝ) ≤ 35/8))
  convert h using 1
  ext x y
  have hd : ⟪x,y⟫_ℝ = xyz x 0 * xyz y 0 + xyz x 1 * xyz y 1 + xyz x 2 * xyz y 2 := by
    rw [← dot]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    exact (add_assoc _ _ _).symm
  simp only [quartic, radius, hd,
    h0, h1, h2, h3, h4, k4, r, f, g, p, q, u, v, z]
  ring

theorem gain_four (S : Finset R3) (a : R3 → ℝ) :
    30*M S a 2 1 ≤ 35*M S a 4 0 + 3*M S a 0 2 := by
  have hh : 35*M S a 4 0 + 3*M S a 0 2 - 30*M S a 2 1 =
      ∑ x ∈ S, ∑ y ∈ S, a x*a y*quartic x y := by
    simp only [M,mul_sum,← sum_add_distrib,← sum_sub_distrib,quartic]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  exact sub_nonneg.mp (hh.symm ▸ quartic_pos S a)

theorem gain_five (S : Finset R3) (a : R3 → ℝ) :
    30*M S a 3 1 ≤ 35*M S a 5 0 + 3*M S a 1 2 := by
  let b := fun i x => a x * xyz x i
  have h : 0 ≤ ∑ i, ∑ x ∈ S, ∑ y ∈ S, b i x * b i y * quartic x y :=
    sum_nonneg fun i _ => quartic_pos S (b i)
  rw [sum_comm] at h
  refine sub_nonneg.mp ?_
  convert h using 1
  simp only [M, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have hh : (∑ i, b i x * b i y * quartic x y) = a x * a y * ⟪x,y⟫_ℝ * quartic x y := by
    rw [← dot, mul_sum, sum_mul]
    unfold b
    exact sum_congr rfl fun i _ => by ring
  rw [hh, quartic]
  ring

end Strichartz.Free.Gauss.Tensor
