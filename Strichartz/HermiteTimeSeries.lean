module

public import Strichartz.HermiteTimeLimit
import all Strichartz.HermiteTimeLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! An absolutely convergent diagonal series for the complete time
average, with no finite-expansion hypothesis. -/
noncomputable section
open MeasureTheory Real Polynomial Finset Filter
open scoped ComplexConjugate InnerProductSpace Topology
namespace Strichartz.Free.Gauss.Line.Fock.Basis

theorem polynomial_diagonal_bound (P : ℝ[X]) (n : ℕ) :
    ‖polynomialMatrix P n n‖ ≤ polynomialBound P := by
  have ha : 0 < (1:ℂ).re := by norm_num
  have hb := evolved_form_bound P 1 0 0 (shifted ha 0 n) (shifted ha 0 n)
  rw [evolved_form_entry ha] at hb
  simpa only [norm_mul,norm_pow,Complex.norm_conj,modePhase_norm ha,
    (shifted ha 0).orthonormal.norm_eq_one,one_pow,one_mul,mul_one] using hb

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

theorem hermite_coeff_summable (f : LineH) :
    Summable (fun n => ‖(shifted ha c).repr f n‖^2) := by
  simpa only [HilbertBasis.repr_apply_apply] using
    (shifted ha c).orthonormal.inner_products_summable f

theorem diagonal_series_summable (P : ℝ[X]) (f g : LineH) :
    Summable (fun n => conj ((shifted ha c).repr f n)*(shifted ha c).repr g n*
      polynomialMatrix P n n) := by
  apply (((hermite_coeff_summable ha c f).add (hermite_coeff_summable ha c g)).mul_left
    (polynomialBound P/2)).of_norm_bounded
  intro n
  rw [norm_mul,norm_mul,Complex.norm_conj]
  calc
    _ ≤ (‖(shifted ha c).repr f n‖*‖(shifted ha c).repr g n‖)*polynomialBound P :=
      mul_le_mul_of_nonneg_left (polynomial_diagonal_bound P n)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by
      have h := mul_nonneg (polynomialBound_pos P).le
        (sq_nonneg (‖(shifted ha c).repr f n‖-‖(shifted ha c).repr g n‖))
      nlinarith only [h]

theorem time_average_hasSum (P : ℝ[X]) (f g : LineH) :
    HasSum (fun n => conj ((shifted ha c).repr f n)*(shifted ha c).repr g n*
      polynomialMatrix P n n)
      (∫ t : ℝ, (OscTime.μ a t:ℂ)*evolvedForm P a c t f g) := by
  have hs := diagonal_series_summable ha c P f g
  have he := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (time_average_diagonal_limit ha c P f g)
  exact he ▸ hs.hasSum

theorem time_average_series (P : ℝ[X]) (f g : LineH) :
    (∫ t : ℝ, (OscTime.μ a t:ℂ)*evolvedForm P a c t f g) =
      ∑' n, conj ((shifted ha c).repr f n)*(shifted ha c).repr g n*polynomialMatrix P n n :=
  (time_average_hasSum ha c P f g).tsum_eq.symm

end Strichartz.Free.Gauss.Line.Fock.Basis
