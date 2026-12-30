module

public import Strichartz.PacketCoefficient
import all Strichartz.PacketCoefficient
public import Strichartz.PacketDiagonal
import all Strichartz.PacketDiagonal
public import Strichartz.PacketCircleSeries
import all Strichartz.PacketCircleSeries

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Summing the homogeneous comparison for real coefficient arrays -/
noncomputable section
open Finset Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Tensor

def series (x y : R3) : ℝ :=
  ∑' j : ℕ, ((‖x‖^2/10)*(‖y‖^2/10))^j / (j.factorial:ℝ)^2

variable (S : Finset R3) (a : R3 → ℝ)

def gramValue := ∑ x ∈ S, ∑ y ∈ S, a x * a y * exp ((1/2)*⟪x,y⟫_ℝ)
def secondValue := ∑ x ∈ S, ∑ y ∈ S, a x * a y * exp (3/10*⟪x,y⟫_ℝ) * series x y

theorem exp_sum (z : ℝ) :
    HasSum (fun m : ℕ => z^m / (m.factorial:ℝ)) (exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem gram_sum : HasSum (G S a) (gramValue S a) := by
  unfold gramValue
  have h (x y : R3) :=
    (exp_sum ((1/2)*⟪x,y⟫_ℝ)).mul_left (a x * a y)
  have he := hasSum_sum (s := S) fun x _ => hasSum_sum (s := S) fun y _ => h x y
  convert he using 1
  ext n
  simp only [G,M,g,mul_sum,pow_zero,mul_one,mul_pow]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

def entry (x y : R3) (p : ℕ × ℕ) : ℝ :=
  w p.1 p.2 * ((a x * (‖x‖^2)^p.2) * (a y * (‖y‖^2)^p.2) * ⟪x,y⟫_ℝ^p.1)

theorem entry_eq (m j : ℕ) (A B X Y z : ℝ) :
    w m j * ((A * X^j) * (B * Y^j) * z^m) =
    A * B * (((3/10*z)^m / ↑m.factorial) *
        ((X/10 * (Y/10))^j / (j.factorial:ℝ)^2)) := by
  simp only [w,two_mul j,pow_add,mul_pow,div_pow]
  ring

theorem product_real {f g : ℕ → ℝ} {x y : ℝ} (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun p : ℕ × ℕ => f p.1 * g p.2) (x*y) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

set_option maxHeartbeats 1000000 in
theorem product_exp (z X Y : ℝ) :
    HasSum (fun p : ℕ × ℕ => (z^p.1 / (p.1.factorial:ℝ)) *
        ((X * Y)^p.2 / (p.2.factorial:ℝ)^2))
      (exp z * ∑' j : ℕ, (X * Y)^j / (j.factorial:ℝ)^2) := by
  have h₁ := exp_sum z
  have h₂ := quadratic_circle_summable X Y
  refine product_real (f := fun i : ℕ => z^i / (i.factorial:ℝ)) (g := fun i : ℕ => (X * Y)^i / (i.factorial:ℝ)^2) ?_ ?_
  · exact h₁
  · exact h₂.hasSum

theorem entry_sum (x y : R3) :
    HasSum (entry a x y) (a x * a y * exp (3/10*⟪x,y⟫_ℝ) * series x y) := by
  rw [mul_assoc (a x * a y)]
  unfold entry
  simp_rw [entry_eq]
  exact (product_exp (3/10*⟪x,y⟫_ℝ) (‖x‖^2/10) (‖y‖^2/10)).mul_left (a x * a y)

theorem second_sum : HasSum (total S a) (secondValue S a) := by
  apply diagonal_sum
  unfold secondValue
  have he := hasSum_sum (s := S) fun x _ => hasSum_sum (s := S) fun y _ => entry_sum a x y
  convert he using 1
  ext p
  simp only [W,M,mul_sum,entry]

theorem second_le (h : Cancel S a) :
    secondValue S a ≤ 4656/10000 * gramValue S a :=
  hasSum_le (per_degree S a h) (second_sum S a) ((gram_sum S a).mul_left _)

end Strichartz.Free.Gauss.Tensor
