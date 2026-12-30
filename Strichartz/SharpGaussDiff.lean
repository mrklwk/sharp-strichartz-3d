module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import all Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
import all Mathlib.Tactic.LinearCombination

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # First and symmetric second exponential differences

The estimates have enough exponential room for an integrable dominant
function under a Gaussian weight. The bounds include t = 0.
-/
noncomputable section
open Filter
open scoped Topology
namespace Strichartz.Free.Gauss

def E (t : ℝ) (z : ℂ) := (Complex.exp (↑t*z)-1) / (↑t:ℂ)
def D (t : ℝ) (z : ℂ) := E t z * E t (-z) * (-1)

theorem E_limit (z : ℂ) :
    Tendsto (fun t : ℝ => E t z) (𝓝[≠] 0) (𝓝 z) := by
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (↑t*z)) z 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const z).cexp
  convert hd.tendsto_slope_zero using 1
  funext t
  simp only [E,zero_add,Complex.ofReal_zero,zero_mul,Complex.exp_zero,div_eq_mul_inv]
  refine Eq.trans ?_ (Complex.real_smul (x := t⁻¹) (z := Complex.exp (↑t*z)-1)).symm
  rw [Complex.ofReal_inv,mul_comm]

theorem E_exp (t : ℝ) (z : ℂ) :
    ‖E t z‖ ≤ ‖z‖ * Real.exp (|t| *‖z‖) := by
  by_cases ht : t = 0
  · simp [E,ht]
  have he := Complex.norm_exp_sub_sum_le_norm_mul_exp (↑t*z) 1
  simp only [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    pow_one,norm_mul,Complex.norm_real,Real.norm_eq_abs] at he
  rw [E,norm_div,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (abs_pos.mpr ht)]
  exact he.trans_eq (by ring)

theorem E_le {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : |t| ≤ r/4) (z : ℂ) :
    ‖E t z‖ ≤ 4/r * Real.exp (r/2*‖z‖) := by
  have h₁ : ‖z‖ ≤ 4/r * Real.exp (r/4*‖z‖) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith only [Real.add_one_le_exp (r/4*‖z‖)]
  have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (norm_nonneg z))
  refine (E_exp t z).trans ((mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)).trans_eq ?_)
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem D_eq {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    D t z = (Complex.exp (↑t*z)+Complex.exp (↑t*(-z))-2) / (↑(t^2) : ℂ) := by
  have he : Complex.exp (↑t*z)*Complex.exp (↑t*(-z)) = 1 := by
    rw [← Complex.exp_add,mul_neg,add_neg_cancel,Complex.exp_zero]
  rw [D,E,E,Complex.ofReal_pow]
  rw [div_mul_div_comm,div_mul_eq_mul_div,← sq]
  apply (div_left_inj' (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht))).mpr
  linear_combination -he

theorem D_limit (z : ℂ) :
    Tendsto (fun t : ℝ => D t z) (𝓝[≠] 0) (𝓝 (z^2)) := by
  have he := ((E_limit z).mul (E_limit (-z))).mul_const (-1)
  rw [show z*(-z)*(-1) = z^2 by ring] at he
  exact he

theorem D_le {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : |t| ≤ r/4) (z : ℂ) :
    ‖D t z‖ ≤ (4/r)^2 * Real.exp (r*‖z‖) := by
  have he := E_le hr ht (-z)
  rw [norm_neg] at he
  rw [D,norm_mul,norm_mul,norm_neg,norm_one,mul_one]
  refine (mul_le_mul (E_le hr ht z) he (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← sq,← Real.exp_add]
  congr 2
  ring

end Strichartz.Free.Gauss
