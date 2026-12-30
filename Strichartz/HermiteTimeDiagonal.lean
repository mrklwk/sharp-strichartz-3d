module

public import Strichartz.HermiteFlowMatrix
import all Strichartz.HermiteFlowMatrix

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Time averaging diagonalizes the actual moving polynomial multiplier.
The opposite-parity terms vanish spatially; equal-parity terms are the
integer phase moments already obtained from the exact time derivative. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re)
include ha

theorem mode_phase_product (t : ℝ) (m n : ℕ) (h : m%2 = n%2) :
    conj (modePhase a t)^m * modePhase a t^n =
      conj (OscTime.ρ a t)^(m/2) * OscTime.ρ a t^(n/2) := by
  have hc : conj (modePhase a t) * modePhase a t = 1 := by
    rw [Complex.conj_mul',modePhase_norm ha]; norm_num
  have hm : m = 2*(m/2)+m%2 := by omega
  have hn : n = 2*(n/2)+m%2 := by omega
  calc
    _ = (conj (modePhase a t)^2)^(m/2) * (modePhase a t^2)^(n/2) *
        (conj (modePhase a t)*modePhase a t)^(m%2) := by
      conv_lhs => rw [hm,hn]
      rw [pow_add,pow_add,pow_mul,pow_mul,mul_pow]
      ring
    _ = _ := by rw [hc,one_pow,mul_one,← map_pow,modePhase_sq ha]

theorem mode_phase_integrable (m n : ℕ) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ) *
      (conj (modePhase a t)^m*modePhase a t^n)) := by
  have hc := modePhase_cont ha
  have hm := OscTime.μ_cont ha
  refine (OscTime.μ_integrable ha).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with t
  simp [norm_pow,modePhase_norm ha,Real.norm_of_nonneg (OscTime.μ_pos ha t).le]

theorem mode_phase_moment (m n : ℕ) (h : m%2 = n%2) :
    (∫ t : ℝ, (OscTime.μ a t:ℂ) * (conj (modePhase a t)^m*modePhase a t^n)) =
      if m=n then (1:ℂ) else 0 := by
  simp_rw [mode_phase_product ha _ m n h,mul_comm (conj _ ^ _)]
  rw [OscTime.moment ha]
  have he : n/2=m/2 ↔ m=n := by omega
  simp only [he]

theorem time_polynomial_integrable (c : ℂ) (P : ℝ[X]) (m n : ℕ) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ) *
      (∫ x : ℝ, (↑(movingWeight P a c t x):ℂ) *
        conj (lineFlow t (shifted ha c m) x) * lineFlow t (shifted ha c n) x)) := by
  simp_rw [flow_polynomial_entry ha c,mul_assoc]
  simpa only [mul_assoc] using (mode_phase_integrable ha m n).mul_const
    (polynomialMatrix P m n)

theorem time_polynomial_diagonal (c : ℂ) (P : ℝ[X]) (m n : ℕ) :
    (∫ t : ℝ, (OscTime.μ a t:ℂ) *
      (∫ x : ℝ, (↑(movingWeight P a c t x):ℂ) *
        conj (lineFlow t (shifted ha c m) x) * lineFlow t (shifted ha c n) x)) =
      if m=n then polynomialMatrix P n n else 0 := by
  simp_rw [flow_polynomial_entry ha c]
  by_cases h : m%2=n%2
  · simp_rw [← mul_assoc _ _ (polynomialMatrix P m n)]
    erw [integral_mul_const]
    erw [mode_phase_moment ha m n h]
    split_ifs with he
    · subst n; simp
    · simp
  · have hne : m ≠ n := by omega
    simp [polynomial_matrix_parity P m n h,hne]

theorem time_polynomial_ground_cross (c : ℂ) (P : ℝ[X]) (n : ℕ) (hn : n ≠ 0) :
    (∫ t : ℝ, (OscTime.μ a t:ℂ) *
      (∫ x : ℝ, (↑(movingWeight P a c t x):ℂ) *
        conj (lineFlow t (shifted ha c 0) x) * lineFlow t (shifted ha c n) x)) = 0 := by
  rw [time_polynomial_diagonal ha c P 0 n,if_neg (Ne.symm hn)]

end Strichartz.Free.Gauss.Line.Fock.Basis
