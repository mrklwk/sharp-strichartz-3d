module

public import Strichartz.HermiteMovingOperator
import all Strichartz.HermiteMovingOperator

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact time averages of finite Hermite expansions. -/
noncomputable section
open MeasureTheory Real Polynomial Finset Filter
open scoped ComplexConjugate InnerProductSpace Topology
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

def shiftedVector (S : Finset ℕ) (b : ℕ → ℂ) : LineH :=
  ∑ n ∈ S, b n • shifted ha c n

theorem shifted_vector_norm (S : Finset ℕ) (b : ℕ → ℂ) :
    ‖shiftedVector ha c S b‖^2 = ∑ n ∈ S, ‖b n‖^2 := by
  rw [@norm_sq_eq_re_inner ℂ]
  change (⟪∑ n ∈ S, b n • shifted ha c n,∑ n ∈ S, b n • shifted ha c n⟫_ℂ).re = _
  rw [(shifted ha c).orthonormal.inner_sum]
  simp only [Complex.conj_mul',Complex.re_sum,← Complex.ofReal_pow,Complex.ofReal_re]

theorem evolved_form_finite (P : ℝ[X]) (t : ℝ) (S : Finset ℕ) (b d : ℕ → ℂ) :
    evolvedForm P a c t (shiftedVector ha c S b) (shiftedVector ha c S d) =
      ∑ m ∈ S, ∑ n ∈ S, conj (b m)*d n*
        evolvedForm P a c t (shifted ha c m) (shifted ha c n) := by
  change ⟪DimFlow.evolve t (∑ m ∈ S, b m • shifted ha c m),
    movingPolynomialAct P a c t (DimFlow.evolve t (∑ n ∈ S, d n • shifted ha c n))⟫_ℂ = _
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  change d n*(conj (b m)*evolvedForm P a c t (shifted ha c m) (shifted ha c n)) = _
  ring

theorem evolved_finite_continuous (P : ℝ[X]) (S : Finset ℕ) (b d : ℕ → ℂ) :
    Continuous (fun t => evolvedForm P a c t (shiftedVector ha c S b) (shiftedVector ha c S d)) := by
  simp_rw [evolved_form_finite,evolved_form_entry ha c]
  have hc := modePhase_cont ha
  fun_prop

theorem time_form_entry_integrable (P : ℝ[X]) (m n : ℕ) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ)*
      evolvedForm P a c t (shifted ha c m) (shifted ha c n)) := by
  simpa only [evolved_form_integral] using time_polynomial_integrable ha c P m n

theorem time_form_entry (P : ℝ[X]) (m n : ℕ) :
    (∫ t : ℝ, (OscTime.μ a t:ℂ)*evolvedForm P a c t (shifted ha c m) (shifted ha c n)) =
      if m=n then polynomialMatrix P n n else 0 := by
  simpa only [evolved_form_integral] using time_polynomial_diagonal ha c P m n

theorem time_form_finite_expansion (P : ℝ[X]) (S : Finset ℕ) (b d : ℕ → ℂ) (t : ℝ) :
    (OscTime.μ a t:ℂ)*evolvedForm P a c t (shiftedVector ha c S b) (shiftedVector ha c S d) =
    ∑ m ∈ S, ∑ n ∈ S, (conj (b m)*d n)*
      ((OscTime.μ a t:ℂ)*evolvedForm P a c t (shifted ha c m) (shifted ha c n)) := by
  rw [evolved_form_finite]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem time_form_finite_integrable (P : ℝ[X]) (S : Finset ℕ) (b d : ℕ → ℂ) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ)*
      evolvedForm P a c t (shiftedVector ha c S b) (shiftedVector ha c S d)) := by
  simp_rw [time_form_finite_expansion]
  exact integrable_finsetSum S fun m _ => integrable_finsetSum S fun n _ =>
    (time_form_entry_integrable ha c P m n).const_mul (conj (b m)*d n)

theorem time_average_finite (P : ℝ[X]) (S : Finset ℕ) (b d : ℕ → ℂ) :
    (∫ t : ℝ, (OscTime.μ a t:ℂ)*
      evolvedForm P a c t (shiftedVector ha c S b) (shiftedVector ha c S d)) =
      ∑ n ∈ S, conj (b n)*d n*polynomialMatrix P n n := by
  simp_rw [time_form_finite_expansion]
  rw [integral_finsetSum S (fun m _ => integrable_finsetSum S fun n _ =>
    (time_form_entry_integrable ha c P m n).const_mul (conj (b m)*d n))]
  apply Finset.sum_congr rfl
  intro m hm
  rw [integral_finsetSum S (fun n _ =>
    (time_form_entry_integrable ha c P m n).const_mul (conj (b m)*d n))]
  calc
    _ = ∑ n ∈ S, (conj (b m)*d n)*(if m=n then polynomialMatrix P n n else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      erw [integral_const_mul,time_form_entry ha c P]
    _ = _ := by simp [mul_ite,hm]

end Strichartz.Free.Gauss.Line.Fock.Basis
