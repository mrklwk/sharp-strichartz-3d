module

public import Strichartz.PacketTrace
import all Strichartz.PacketTrace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Tensor

variable (S : Finset R3) (a : R3 → ℝ)

def M (m j : ℕ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, (a x * (‖x‖^2)^j) * (a y * (‖y‖^2)^j) * ⟪x,y⟫_ℝ^m

theorem M_nonneg (m j : ℕ) : 0 ≤ M S a m j :=
  powers_pos m S (fun x => a x * (‖x‖^2)^j)

theorem compare {m : ℕ} {b c : ℝ} (h : pos (difference m b c)) (j : ℕ) :
    c * M S a m (j+1) ≤ b * M S a (m+2) j := by
  apply sub_nonneg.mp
  specialize h S (fun x => a x * (‖x‖^2)^j)
  convert h using 1
  simp only [M,mul_sum,← sum_sub_distrib,difference,pow_succ (‖_‖^2)]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem trace_bound (m j : ℕ) :
    ((m:ℝ)+1)*M S a m j ≤ ((↑(m+2*j):ℝ)+1)*M S a (m+2*j) 0 := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    have h := compare S a (angular m) j
    rw [show m+2*(j+1)=m+2+2*j by omega]
    refine h.trans ?_
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc,show (2:ℝ)+1=3 by norm_num]
      using ih (m+2)

structure Cancel : Prop where
  zero : ∑ x ∈ S, a x = 0
  first : ∀ y : R3, ∑ x ∈ S, a x * ⟪x,y⟫_ℝ = 0
  radial : ∑ x ∈ S, a x * ‖x‖^2 = 0

theorem M_zero (j : ℕ) : M S a 0 j = (∑ x ∈ S, a x * (‖x‖^2)^j)^2 := by
  simp only [M,pow_zero,mul_one,sq (∑ x ∈ S, _),sum_mul_sum]

theorem M_first (h : Cancel S a) : M S a 1 0 = 0 := by
  simp only [M,pow_zero,mul_one,pow_one]
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  simp only [mul_comm (a _) (a y),mul_assoc,← mul_sum,h.first,mul_zero]

def g (n : ℕ) : ℝ := (1/2:ℝ)^n / (n.factorial : ℝ)
def w (m j : ℕ) : ℝ :=
  ((3/10:ℝ)^m * (1/10:ℝ)^(2*j)) / ((m.factorial:ℝ) * (j.factorial:ℝ)^2)
def G (n : ℕ) := g n * M S a n 0
def W (m j : ℕ) := w m j * M S a m j
def total (n : ℕ) := ∑ j ∈ range (n/2+1), W S a (n-2*j) j

theorem G_nonneg (n : ℕ) : 0 ≤ G S a n :=
  mul_nonneg (by unfold g; positivity) (M_nonneg S a n 0)

theorem W_nonneg (m j : ℕ) : 0 ≤ W S a m j :=
  mul_nonneg (by unfold w; positivity) (M_nonneg S a m j)

end Strichartz.Free.Gauss.Tensor
