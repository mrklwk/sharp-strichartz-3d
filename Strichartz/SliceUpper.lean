module

public import Strichartz.SliceComplex
import all Strichartz.SliceComplex

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A uniform logarithmic derivative bound on a thin upper shell. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model Slice

theorem upper_lt {x : ℝ} (hx : x < 1) (hu : u < x) : level x < 1 := by
  rw [level,if_neg hu.not_ge,← div_inv_eq_mul,div_lt_iff₀ (by positivity),one_mul,← exp_neg]
  linarith only [Real.add_one_lt_exp (show -(1-x) ≠ 0 by linarith)]

theorem shell_gradient {A : ℂ → ℂ} (h : Admissible A) {x : ℝ} (hx : x < 1)
    (hu : u < x) {z : ℂ} (ha : level x ≤ overlap A z) (hb : overlap A z < 1) :
    x * ‖deriv A z / A z - conj z‖^2 ≤ (1-x)^2 := by
  rw [level,if_neg hu.not_ge] at ha
  have hc : Continuous (fun t : ℝ => t*exp (1-t)) := by fun_prop
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hx.le hc.continuousOn
    (show overlap A z ∈ Icc (x*exp (1-x)) (1*exp (1-1)) from ⟨ha,by simpa using hb.le⟩)
  have hy' : y < 1 := lt_of_le_of_ne hy.2 (by
    intro heq
    rw [heq] at he
    exact hb.ne (by simpa using he.symm))
  have hd := fock_derivative ((u₀.trans hu).trans_le hy.1) hy' h.hol h.bounded he.symm
  exact (mul_le_mul_of_nonneg_right hy.1 (sq_nonneg _)).trans (hd.trans
    (pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left hy.1 1) 2))

theorem shell_weight {A : ℂ → ℂ} (h : Admissible A) {x r : ℝ} (hx : x < 1) (hu : u < x)
    (hr : level x < r) (hr' : r < 1) (z : ℂ) :
    x * (deriv (cutoff (level x) r) (overlap A z)*overlap A z*
      ‖deriv A z / A z - conj z‖^2) ≤
    ((1-x)^2*r) * deriv (cutoff (level x) r) (overlap A z) := by
  by_cases ht : overlap A z ∈ Ioo (level x) r
  · have hd := shell_gradient h hx hu ht.1.le (ht.2.trans hr')
    have he := mul_le_mul (show overlap A z ≤ r from ht.2.le) hd
      (mul_nonneg (u₀.trans hu).le (sq_nonneg _)) ((level_pos (u₀.trans hu)).trans hr).le
    linarith only [mul_le_mul_of_nonneg_left he (cutoff_deriv_nonneg hr (overlap A z))]
  simp [cutoff_deriv_zero ht]

theorem area_eq (f : ℂ → ℝ) : (∫ z, f z ∂area) = π⁻¹*(∫ z, f z) := by
  rw [area,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

end Strichartz.Free.Gauss.Line.Fock
