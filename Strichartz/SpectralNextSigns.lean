module

public import Strichartz.SpectralNextTaylor
import all Strichartz.SpectralNextTaylor
public import Strichartz.SpectralNextTensor
import all Strichartz.SpectralNextTensor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Positivity of the actual fixed-total-degree Cartesian Gram blocks.
The alternating one-dimensional signs cancel exactly in four dimensions. -/
noncomputable section
open Finset Real Polynomial
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext

def realQuadratic (b : ℝ) (n : ℕ) : ℝ :=
  if n%2=0 then b^(n/2)/((n/2).factorial:ℝ) else 0
def positiveCoefficient (q b : ℝ) (n m : ℕ) : ℝ :=
  ∑ i ∈ range (n+1),if i≤m then
    q^i/(i.factorial:ℝ)*realQuadratic b (n-i)*realQuadratic b (m-i) else 0

theorem quadratic_cast (b : ℝ) (n : ℕ) :
    quadCoeff (b:ℂ) n=(realQuadratic b n:ℂ) := by
  unfold quadCoeff realQuadratic
  split_ifs <;> push_cast <;> rfl

theorem positive_cast (q b : ℝ) (n m : ℕ) :
    columnCoefficient (q:ℂ) (b:ℂ) n m=(positiveCoefficient q b n m:ℂ) := by
  unfold columnCoefficient positiveCoefficient
  push_cast
  apply sum_congr rfl
  intro i hi
  split_ifs
  · simp only [quadratic_cast,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_pow,Complex.ofReal_natCast]
  · rfl

theorem positive_coefficient_nonneg {q b : ℝ} (hq : 0≤q) (hb : 0≤b) (n m : ℕ) :
    0≤positiveCoefficient q b n m := by
  unfold positiveCoefficient
  apply sum_nonneg
  intro i hi
  split_ifs
  · apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · unfold realQuadratic; split_ifs <;> positivity
    · unfold realQuadratic; split_ifs <;> positivity
  · exact le_rfl

theorem quadratic_phase (b z : ℂ) (hz : z^2=-1) (n : ℕ) :
    quadCoeff (-b) n=z^n*quadCoeff b n := by
  unfold quadCoeff
  split_ifs with hn
  · have he : n=2*(n/2) := by omega
    have hp : z^n=(-1:ℂ)^(n/2) := by conv_lhs => rw [he,pow_mul,hz]
    rw [hp,neg_pow]
    ring
  · simp

theorem circle_phase_cancel (n m i : ℕ) (hin : i≤n) (him : i≤m) :
    Complex.I^(n-i)*conj Complex.I^(m-i)=Complex.I^n*conj Complex.I^m := by
  have hu : Complex.I^i*conj Complex.I^i=1 := by
    rw [← mul_pow,Complex.mul_conj,Complex.normSq_I,Complex.ofReal_one,one_pow]
  calc
    _ = (Complex.I^(n-i)*conj Complex.I^(m-i))*(Complex.I^i*conj Complex.I^i) := by rw [hu,mul_one]
    _ = _ := by
      rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.sub_add_cancel hin,Nat.sub_add_cancel him]

theorem column_phase (q b : ℂ) (n m : ℕ) :
    columnCoefficient q (-b) n m=(Complex.I^n*conj Complex.I^m)*columnCoefficient q b n m := by
  unfold columnCoefficient
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases him : i≤m
  · rw [if_pos him,if_pos him,quadratic_phase b Complex.I Complex.I_sq,
      quadratic_phase b (conj Complex.I) (by simp)]
    have hin : i≤n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [← circle_phase_cancel n m i hin him]
    ring
  · simp [him]

def positiveLine (n m : ℕ) : ℝ :=
  √(n.factorial:ℝ)*√(m.factorial:ℝ)*positiveCoefficient (3/5) (1/5) n m

theorem positive_line_nonneg (n m : ℕ) : 0≤positiveLine n m :=
  mul_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    (positive_coefficient_nonneg (by norm_num) (by norm_num) n m)

theorem gaussian_entry_phase (n m : ℕ) :
    polynomialMatrix X n m=polynomialMatrix X 0 0*(Complex.I^n*conj Complex.I^m)*(positiveLine n m:ℂ) := by
  have hn : (↑√(n.factorial:ℝ):ℂ)≠0 := by
    exact_mod_cast (sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  have hm : (↑√(m.factorial:ℝ):ℂ)≠0 := by
    exact_mod_cast (sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  have h := gaussian_matrix_coefficients n m
  rw [column_phase,show (3/5:ℂ)=((3/5:ℝ):ℂ) by norm_num,
    show (1/5:ℂ)=((1/5:ℝ):ℂ) by norm_num,positive_cast] at h
  apply (div_eq_iff (mul_ne_zero hn hm)).mp at h
  rw [h,positiveLine]
  push_cast
  ring

def positiveFour (n m : Index) : ℝ :=
  (positiveLine n.1.1 m.1.1*positiveLine n.1.2 m.1.2)*
    (positiveLine n.2.1 m.2.1*positiveLine n.2.2 m.2.2)

theorem positive_four_nonneg (n m : Index) : 0≤positiveFour n m :=
  mul_nonneg (mul_nonneg (positive_line_nonneg _ _) (positive_line_nonneg _ _))
    (mul_nonneg (positive_line_nonneg _ _) (positive_line_nonneg _ _))

theorem equal_degree_entry (n m : Index) (h : degree n=degree m) :
    entry X n m=((3/5:ℝ)^2*positiveFour n m:ℝ) := by
  have hp : Complex.I^degree n*conj Complex.I^degree m=1 := by
    rw [h,← mul_pow,Complex.mul_conj,Complex.normSq_I,Complex.ofReal_one,one_pow]
  have he : entry X n m=polynomialMatrix X 0 0^4*
      (Complex.I^degree n*conj Complex.I^degree m)*(positiveFour n m:ℂ) := by
    unfold entry entry₂
    conv_lhs => lhs; lhs; rw [gaussian_entry_phase]
    conv_lhs => lhs; rhs; rw [gaussian_entry_phase]
    conv_lhs => rhs; lhs; rw [gaussian_entry_phase]
    conv_lhs => rhs; rhs; rw [gaussian_entry_phase]
    simp only [positiveFour,degree,pow_add,Complex.ofReal_mul]
    ring
  rw [he,hp,mul_one,gaussian_ground_fourth]
  push_cast
  rfl

end Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
