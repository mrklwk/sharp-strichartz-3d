module

public import Strichartz.PacketEnergy
import all Strichartz.PacketEnergy
public import Strichartz.SharpGaussSpectrumCos
import all Strichartz.SharpGaussSpectrumCos

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exact coefficients for the traced Gaussian expansion -/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Tensor
open Spectrum

theorem cos_even (j : ℕ) :
    cosMoment (2*j) = ↑(2*j).factorial / (2^(2*j) * (j.factorial:ℝ)^2) := by
  induction j with
  | zero => simp [cosMoment_zero]
  | succ j ih =>
    rw [Nat.mul_succ,cosMoment_step,ih,Nat.factorial_succ (2*j+1),
      Nat.factorial_succ (2*j),Nat.factorial_succ j,pow_add]
    push_cast
    field_simp
    ring

theorem even_bin (m j : ℕ) :
    bin ↑(m+2*j+1) (2*j) =
      (↑(m+2*j+1).factorial:ℝ) / (↑(2*j).factorial * ↑(m+1).factorial) := by
  have h : 2*j ≤ m+2*j+1 := by omega
  rw [bin_nat h,eq_div_iff (by positivity),← mul_assoc]
  have e := Nat.choose_mul_factorial_mul_factorial h
  rw [show m+2*j+1-2*j=m+1 by omega] at e
  exact_mod_cast e

set_option maxHeartbeats 700000 in
theorem coefficient (m j : ℕ) :
    term (m+2*j+1) (2*j) * g (m+2*j) =
      (3/5 * w m j / ((m:ℝ)+1)) * ((↑(m+2*j):ℝ)+1) := by
  rw [term,even_bin,cos_even,show m+2*j+1-2*j=m+1 by omega,g,w,
    Nat.factorial_succ (m+2*j),Nat.factorial_succ m,pow_succ,pow_add]
  push_cast
  rw [show (3/10:ℝ) = 3/5 * (1/2) by norm_num,
    show (1/10:ℝ) = (2/5)*(1/2)/2 by norm_num]
  simp only [mul_pow,div_pow]
  field_simp
  ring

variable (S : Finset R3) (a : R3 → ℝ)

theorem compare_term (m j : ℕ) :
    3/5 * W S a m j ≤ term (m+2*j+1) (2*j) * G S a (m+2*j) := by
  rw [G,← mul_assoc,coefficient,mul_assoc]
  have hw : 0 ≤ 3/5 * w m j / ((m:ℝ)+1) := by unfold w; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (trace_bound S a m j) hw)
  unfold W
  apply le_of_eq
  field_simp

theorem even_sum (n : ℕ) :
    ∑ j ∈ range (n/2+1), term (n+1) (2*j) ≤ I (n+1) := by
  rw [I_sum]
  let t := (range (n/2+1)).image (fun j => 2*j)
  have ht : t ⊆ range (n+1+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simp only [mem_range] at *
    omega
  have he : ∑ j ∈ range (n/2+1), term (n+1) (2*j) = ∑ i ∈ t, term (n+1) i :=
    (sum_image (f := term (n+1)) (s := range (n/2+1)) (g := fun j => 2*j)
      (by intro i _ j _ h; dsimp at h; omega)).symm
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg ht fun i hi _ => term_nonneg (by
    simp only [mem_range] at hi
    omega)

end Strichartz.Free.Gauss.Tensor

namespace Strichartz.Free.Gauss.Tensor
open Spectrum

variable (S : Finset R3) (a : R3 → ℝ)

theorem higher (n : ℕ) (hn : 4 ≤ n) :
    total S a n ≤ 4656/10000 * G S a n := by
  have h : 3/5 * total S a n ≤ 3/5 * (4656/10000 * G S a n) := by
    rw [total,mul_sum,← mul_assoc,← I_five]
    calc
      _ ≤ ∑ j ∈ range (n/2+1), term (n+1) (2*j) * G S a n := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.mp hj
        have ht := compare_term S a (n-2*j) j
        rw [Nat.sub_add_cancel (by omega : 2*j ≤ n)] at ht
        exact ht
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((even_sum n).trans (I_anti (by omega))) (G_nonneg S a n)
  exact le_of_mul_le_mul_left h (by norm_num)

set_option maxHeartbeats 600000 in
theorem per_degree (h : Cancel S a) (n : ℕ) :
    total S a n ≤ 4656/10000 * G S a n := by
  by_cases hn : 4 ≤ n
  · exact higher S a n hn
  have hz : M S a 0 0 = 0 := by simp [M_zero,h.zero]
  have hr : M S a 0 1 = 0 := by simp [M_zero,h.radial]
  have hf := M_first S a h
  have he := compare S a third 0
  interval_cases n <;>
    norm_num [total,W,G,w,g,sum_range_succ,Nat.factorial,hz,hr,hf]
  all_goals linarith [M_nonneg S a 2 0,M_nonneg S a 3 0]

end Strichartz.Free.Gauss.Tensor
