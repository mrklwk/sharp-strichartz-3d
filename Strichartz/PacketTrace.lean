module

public import Strichartz.PacketTensor
import all Strichartz.PacketTensor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Contraction of symmetric powers in three dimensions
The sum of the three infinitesimal rotation energies is nonnegative.
At degree three we retain the exact bound by exhibiting the harmonic part.
-/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Tensor

def A (x : R3) := coord ((0,-xyz x 2),xyz x 1)
def B (x : R3) := coord ((xyz x 2,0),-xyz x 0)
def C (x : R3) := coord ((-xyz x 1,xyz x 0),0)

theorem axes (x y : R3) :
    ⟪A x,A y⟫_ℝ + ⟪B x,B y⟫_ℝ + ⟪C x,C y⟫_ℝ = 2 * ⟪x,y⟫_ℝ ∧
    ⟪A x,y⟫_ℝ*⟪x,A y⟫_ℝ + ⟪B x,y⟫_ℝ*⟪x,B y⟫_ℝ + ⟪C x,y⟫_ℝ*⟪x,C y⟫_ℝ =
      ⟪x,y⟫_ℝ^2 - ‖x‖^2*‖y‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [← dot]
  simp [A,B,C,coord,xyz,Fin.sum_univ_succ]
  constructor <;> ring

def difference (m : ℕ) (b c : ℝ) (x y : R3) :=
  b * ⟪x,y⟫_ℝ^(m+2) - c * (‖x‖^2 * ‖y‖^2 * ⟪x,y⟫_ℝ^m)

theorem angular (m : ℕ) : pos (difference m (m+3) (m+1)) := by
  have he : (fun x y => variation A (m+2) x y + variation B (m+2) x y +
      variation C (m+2) x y) =
      (fun x y => ((m:ℝ)+2) * difference m (m+3) (m+1) x y) := by
    ext x y
    obtain ⟨h₁,h₂⟩ := axes x y
    unfold variation difference d1 d2
    rw [show m+2-1=m+1 by omega, Nat.add_sub_cancel, pow_succ, pow_add]
    push_cast
    linear_combination ((m:ℝ)+2)*⟪x,y⟫_ℝ^m*⟪x,y⟫_ℝ * h₁ +
      ((m:ℝ)+2)*((m:ℝ)+1)*⟪x,y⟫_ℝ^m * h₂
  have hh := ((deriv_pos A (m+2)).add (deriv_pos B (m+2))).add (deriv_pos C (m+2))
  rw [he] at hh
  intro S a
  specialize hh S a
  simp only [mul_left_comm (a _ * a _) ((m:ℝ)+2),← mul_sum] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity : (0:ℝ) < m+2)

def harmonic (i j k : Fin 3) (x y : R3) :=
  let f (z : R3) := xyz z i ^ 3 - 3 * xyz z i * xyz z j ^ 2
  let g (z : R3) := xyz z i ^ 3 - 3 * xyz z i * xyz z k ^ 2
  let l (z : R3) := xyz z i * (xyz z j ^ 2 - xyz z k ^ 2)
  f x * f y + g x * g y + 3 * (l x * l y)

theorem harmonic_pos (i j k : Fin 3) : pos (harmonic i j k) := by
  let f (z : R3) := xyz z i ^ 3 - 3 * xyz z i * xyz z j ^ 2
  let g (z : R3) := xyz z i ^ 3 - 3 * xyz z i * xyz z k ^ 2
  let l (z : R3) := xyz z i * (xyz z j ^ 2 - xyz z k ^ 2)
  exact ((rankone f).add (rankone g)).add ((rankone l).scale (by norm_num : (0:ℝ) ≤ 3))

set_option maxHeartbeats 1600000 in
theorem third : pos (difference 1 5 3) := by
  let t (z : R3) := xyz z 0 * xyz z 1 * xyz z 2
  have he : difference 1 5 3 = (fun x y => harmonic 0 1 2 x y + harmonic 1 2 0 x y +
      harmonic 2 0 1 x y + 30*(t x * t y)) := by
    ext x y
    unfold difference
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← dot,← dot,← dot]
    simp only [harmonic,t,Fin.sum_univ_succ]
    norm_num
    ring
  rw [he]
  exact (((harmonic_pos 0 1 2).add (harmonic_pos 1 2 0)).add (harmonic_pos 2 0 1)).add
    ((rankone t).scale (by norm_num : (0:ℝ) ≤ 30))

end Strichartz.Free.Gauss.Tensor
