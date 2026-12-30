module

public import Strichartz.SpectralNextSigns
import all Strichartz.SpectralNextSigns

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The two exceptional Cartesian mean blocks, at degrees three and
four, are evaluated exactly for the actual Gaussian-weighted matrix. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext

theorem pair_equal_degree (n m : ℕ × ℕ) (h : n.1+n.2=m.1+m.2) :
    entry₂ X n m=((3/5:ℝ)*(positiveLine n.1 m.1*positiveLine n.2 m.2):ℝ) := by
  have hp : Complex.I^(n.1+n.2)*conj Complex.I^(m.1+m.2)=1 := by
    rw [h,← mul_pow,Complex.mul_conj,Complex.normSq_I,Complex.ofReal_one,one_pow]
  have he : entry₂ X n m=polynomialMatrix X 0 0^2*
      (Complex.I^(n.1+n.2)*conj Complex.I^(m.1+m.2))*
        ((positiveLine n.1 m.1*positiveLine n.2 m.2):ℂ) := by
    unfold entry₂
    conv_lhs => lhs; rw [gaussian_entry_phase]
    conv_lhs => rhs; rw [gaussian_entry_phase]
    simp only [pow_add,Complex.ofReal_mul]
    ring
  rw [he,hp,mul_one,gaussian_ground_square]
  push_cast
  rfl

theorem positiveLine_zero : positiveLine 0 0=1 := by
  norm_num [positiveLine,positiveCoefficient,realQuadratic,sum_range_succ]

theorem positiveLine_three : positiveLine 3 3=9/25 := by
  norm_num [positiveLine,positiveCoefficient,realQuadratic,sum_range_succ,
    Real.mul_self_sqrt (by norm_num : (0:ℝ)≤6)]

theorem positiveLine_four : positiveLine 4 4=39/125 := by
  norm_num [positiveLine,positiveCoefficient,realQuadratic,sum_range_succ,
    Real.mul_self_sqrt (by norm_num : (0:ℝ)≤24)]

theorem positiveLine_odd_zero : positiveLine 3 0=0 ∧ positiveLine 0 3=0 := by
  norm_num [positiveLine,positiveCoefficient,realQuadratic,sum_range_succ]

theorem positiveLine_four_cross : positiveLine 4 0*positiveLine 0 4=6/625 := by
  norm_num [positiveLine,positiveCoefficient,realQuadratic,sum_range_succ]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤24)]

def axisGram (n : ℕ) (a b : ℂ) : ℝ :=
  (5/3:ℝ)*((conj a*a)*entry₂ X (n,0) (n,0)+
    (conj a*b)*entry₂ X (n,0) (0,n)+
    (conj b*a)*entry₂ X (0,n) (n,0)+
    (conj b*b)*entry₂ X (0,n) (0,n)).re

theorem degree_three_mean (a b : ℂ) :
    axisGram 3 a b=9/25*(‖a‖^2+‖b‖^2) := by
  unfold axisGram
  rw [pair_equal_degree _ _ (by norm_num),pair_equal_degree _ _ (by norm_num),
    pair_equal_degree _ _ (by norm_num),pair_equal_degree _ _ (by norm_num)]
  simp only [positiveLine_zero,positiveLine_three,positiveLine_odd_zero.1,positiveLine_odd_zero.2]
  simp [Complex.conj_mul',← Complex.ofReal_pow]
  ring

theorem degree_four_mean (a b : ℂ) :
    axisGram 4 a b ≤ 201/625*(‖a‖^2+‖b‖^2) := by
  have hab : (conj a*b).re+(conj b*a).re ≤ ‖a‖^2+‖b‖^2 := by
    have ha := Complex.re_le_norm (conj a*b)
    have hb := Complex.re_le_norm (conj b*a)
    simp only [norm_mul,Complex.norm_conj] at ha hb
    nlinarith only [ha,hb,sq_nonneg (‖a‖-‖b‖)]
  have he : axisGram 4 a b=39/125*(‖a‖^2+‖b‖^2)+
      6/625*((conj a*b).re+(conj b*a).re) := by
    unfold axisGram
    rw [pair_equal_degree _ _ (by norm_num),pair_equal_degree _ _ (by norm_num),
      pair_equal_degree _ _ (by norm_num),pair_equal_degree _ _ (by norm_num)]
    simp only [positiveLine_zero,positiveLine_four,positiveLine_four_cross,
      mul_comm (positiveLine 0 4) (positiveLine 4 0)]
    simp [Complex.conj_mul',← Complex.ofReal_pow]
    ring
  rw [he]
  linarith only [hab]

def axisWave (n : ℕ) (a b : ℂ) (x : ℝ × ℝ) : ℂ :=
  a*mode₂ (n,0) x+b*mode₂ (0,n) x

set_option maxHeartbeats 800000 in
theorem axisGram_integral (n : ℕ) (a b : ℂ) :
    axisGram n a b=(5/3:ℝ)*
      (∫ x : ℝ × ℝ, (weight₂ X x:ℂ)*conj (axisWave n a b x)*axisWave n a b x).re := by
  let T := fun i j : ℕ × ℕ => fun x : ℝ × ℝ =>
    (weight₂ X x:ℂ)*conj (mode₂ i x)*mode₂ j x
  have he (x : ℝ × ℝ) : (weight₂ X x:ℂ)*conj (axisWave n a b x)*axisWave n a b x =
      (conj a*a)*T (n,0) (n,0) x+(conj a*b)*T (n,0) (0,n) x+
      (conj b*a)*T (0,n) (n,0) x+(conj b*b)*T (0,n) (0,n) x := by
    simp only [axisWave,T,map_add,map_mul]
    ring
  have h00 := (pair_integrable X (n,0) (n,0)).const_mul (conj a*a)
  have h01 := (pair_integrable X (n,0) (0,n)).const_mul (conj a*b)
  have h10 := (pair_integrable X (0,n) (n,0)).const_mul (conj b*a)
  have h11 := (pair_integrable X (0,n) (0,n)).const_mul (conj b*b)
  simp_rw [he]
  erw [integral_add ((h00.add h01).add h10) h11,
    integral_add (h00.add h01) h10,integral_add h00 h01]
  erw [integral_const_mul (conj a*a) (T (n,0) (n,0)),
    integral_const_mul (conj a*b) (T (n,0) (0,n)),
    integral_const_mul (conj b*a) (T (0,n) (n,0)),
    integral_const_mul (conj b*b) (T (0,n) (0,n))]
  dsimp only [T]
  erw [pair_integral X (n,0) (n,0),pair_integral X (n,0) (0,n),
    pair_integral X (0,n) (n,0),pair_integral X (0,n) (0,n)]
  simp only [axisGram]

theorem degree_three_integral (a b : ℂ) :
    (5/3:ℝ)*(∫ x : ℝ × ℝ, (weight₂ X x:ℂ)*
      conj (axisWave 3 a b x)*axisWave 3 a b x).re=9/25*(‖a‖^2+‖b‖^2) := by
  rw [← axisGram_integral,degree_three_mean]

theorem degree_four_integral (a b : ℂ) :
    (5/3:ℝ)*(∫ x : ℝ × ℝ, (weight₂ X x:ℂ)*
      conj (axisWave 4 a b x)*axisWave 4 a b x).re≤201/625*(‖a‖^2+‖b‖^2) := by
  rw [← axisGram_integral]
  exact degree_four_mean a b

end Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
