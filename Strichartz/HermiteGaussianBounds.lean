module

public import Strichartz.HermiteGaussianValues
import all Strichartz.HermiteGaussianValues

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Uniform analytic diagonal bounds. At Gaussian parameter three the
recurrence propagates any bound for two consecutive indices. Between
parameters one and two the entire sequence is decreasing. -/
noncomputable section
open Real
namespace Strichartz.Free.Gauss.Line.Fock.Basis

theorem gaussian_three_pair_bound {C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (h0 : gaussianDiagonal 3 N ≤ C) (h1 : gaussianDiagonal 3 (N+1) ≤ C) (k : ℕ) :
    gaussianDiagonal 3 (N+k) ≤ C ∧ gaussianDiagonal 3 (N+k+1) ≤ C := by
  induction k with
  | zero => simpa using And.intro h0 h1
  | succ k ih =>
    have hr := gaussian_diagonal_recurrence (b:=3) (by norm_num) (N+k)
    have hb0 := mul_le_mul_of_nonneg_left ih.1 (by positivity : 0 ≤ ((N+k:ℕ):ℝ)+1)
    have hb1 := mul_le_mul_of_nonneg_left ih.2 (by positivity : 0 ≤ 2*((N+k:ℕ):ℝ)+3)
    have hp : 0 < 3*(((N+k:ℕ):ℝ)+2) := by positivity
    constructor
    · simpa [Nat.add_assoc] using ih.2
    · have h : gaussianDiagonal 3 (N+k+2) ≤ C := by
        apply (mul_le_mul_iff_right₀ hp).mp
        nlinarith only [hr,hb0,hb1,hC]
      simpa [Nat.add_assoc] using h

theorem gaussian_three_tail {C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (h0 : gaussianDiagonal 3 N ≤ C) (h1 : gaussianDiagonal 3 (N+1) ≤ C)
    (n : ℕ) (hn : N ≤ n) : gaussianDiagonal 3 n ≤ C := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (gaussian_three_pair_bound hC N h0 h1 k).1

private theorem sqrt_three_lower : (5/3:ℝ) ≤ √3 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  nlinarith

theorem gaussian_three_nonzero (n : ℕ) (hn : 1 ≤ n) : gaussianDiagonal 3 n ≤ 1/5 := by
  have hb : 1/(3*√3) ≤ (1/5:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 3*√3)).mpr
    linarith [sqrt_three_lower]
  exact gaussian_three_tail (by norm_num) 1
    (by simpa [gaussian_diagonal_one (by norm_num : (0:ℝ) < 3)] using hb)
    (by simpa [gaussian_three_two] using hb) n hn

theorem gaussian_three_high (n : ℕ) (hn : 3 ≤ n) : gaussianDiagonal 3 n ≤ 7/45 := by
  have h3 : gaussianDiagonal 3 3 ≤ 7/45 := by
    rw [gaussian_three_three]
    apply (div_le_iff₀ (by positivity : 0 < 27*√3)).mpr
    linarith [sqrt_three_lower]
  have h4 : gaussianDiagonal 3 4 ≤ 7/45 := by
    rw [gaussian_three_four]
    apply (div_le_iff₀ (by positivity : 0 < 81*√3)).mpr
    linarith [sqrt_three_lower]
  exact gaussian_three_tail (by norm_num) 3 h3 h4 n hn

theorem gaussian_diagonal_step {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2) (n : ℕ) :
    gaussianDiagonal b (n+1) ≤ gaussianDiagonal b n := by
  have hb0 : 0 < b := by linarith
  induction n with
  | zero =>
    rw [gaussian_diagonal_zero hb0,gaussian_diagonal_one hb0]
    apply one_div_le_one_div_of_le (sqrt_pos.mpr hb0)
    nlinarith [sqrt_nonneg b]
  | succ n ih =>
    have hr := gaussian_diagonal_recurrence hb0 n
    have hcoef : (b-2)*((n:ℝ)+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hmul := mul_le_mul_of_nonpos_left ih hcoef
    have hpos : 0 < b*((n:ℝ)+2) := by positivity
    have hn := gaussian_diagonal_nonneg b (n+1)
    apply (mul_le_mul_iff_right₀ hpos).mp
    have h : 0 ≤ (b-1)*gaussianDiagonal b (n+1) := mul_nonneg (by linarith) hn
    change (b*((n:ℝ)+2))*gaussianDiagonal b (n+2) ≤ _
    nlinarith only [hr,hmul,h]

theorem gaussian_diagonal_antitone {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2) :
    Antitone (gaussianDiagonal b) :=
  antitone_nat_of_succ_le (gaussian_diagonal_step hb hb')

end Strichartz.Free.Gauss.Line.Fock.Basis
