module

public import Strichartz.OscTimePhase
import all Strichartz.OscTimePhase
public import Strichartz.PacketCircleSeries
import all Strichartz.PacketCircleSeries

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact Gaussian time integration. Absolute convergence of the two
exponential series gives an integrable majorant for the product on the
whole line. The time phase moments leave only the diagonal terms. -/
noncomputable section
open MeasureTheory Real Filter
open scoped ComplexConjugate Topology
namespace Strichartz.Free.Gauss.OscTime

private def weight (u v : ℂ) (p : ℕ × ℕ) :=
  (u^p.1 / ↑p.1.factorial) * (v^p.2 / ↑p.2.factorial)

private def term (a u v : ℂ) (p : ℕ × ℕ) (t : ℝ) :=
  weight u v p * ((μ a t:ℂ) * (ρ a t ^ p.1 * conj (ρ a t) ^ p.2))

private theorem weight_sum (u v : ℂ) :
    HasSum (weight u v) (Complex.exp (u+v)) := by
  rw [Complex.exp_add,Complex.exp_eq_exp_ℂ]
  have hu := NormedSpace.expSeries_div_hasSum_exp u
  have hv := NormedSpace.expSeries_div_hasSum_exp v
  have hs := summable_mul_of_summable_norm hu.summable.norm hv.summable.norm
  have h := hu.mul hv hs
  exact h

private theorem term_sum (a u v : ℂ) (t : ℝ) :
    HasSum (fun p => term a u v p t)
      ((μ a t:ℂ) * Complex.exp (u*ρ a t + v*conj (ρ a t))) := by
  refine ((weight_sum (u*ρ a t) (v*conj (ρ a t))).mul_left (μ a t:ℂ)).congr_fun
    fun p => ?_
  simp only [term,weight,mul_pow]
  ring

variable {a : ℂ} (ha : 0 < a.re)
include ha

theorem time_integrable (u v : ℂ) :
    Integrable (fun t => (μ a t:ℂ) * Complex.exp (u*ρ a t + v*conj (ρ a t))) := by
  have hc := ρ_cont ha
  have hm := μ_cont ha
  refine ((μ_integrable ha).mul_const (exp (‖u‖+‖v‖))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with t
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (μ_pos ha t).le]
  apply mul_le_mul_of_nonneg_left _ (μ_pos ha t).le
  refine (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ?_)
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_conj,ρ_norm ha,mul_one,le_refl]

private theorem integral_terms (u v : ℂ) :
    HasSum (fun p => ∫ t, term a u v p t)
      (∫ t, (μ a t:ℂ) * Complex.exp (u*ρ a t + v*conj (ρ a t))) := by
  have hc := ρ_cont ha
  have hm := μ_cont ha
  have hB := (weight_sum u v).summable.norm
  refine hasSum_integral_of_dominated_convergence (F := term a u v)
    (fun p t => ‖weight u v p‖ * μ a t) ?_ ?_ (.of_forall fun t => hB.mul_right _)
    ?_ (.of_forall (term_sum a u v))
  · intro p
    exact Continuous.aestronglyMeasurable (by unfold term; fun_prop)
  · intro p
    filter_upwards with t
    simp only [term,norm_mul,norm_pow,Complex.norm_conj,ρ_norm ha,one_pow,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (μ_pos ha t).le,le_refl]
  · simp_rw [tsum_mul_right]
    exact (μ_integrable ha).const_mul _

theorem time_hasSum (u v : ℂ) :
    HasSum (fun k : ℕ => (u*v)^k / (k.factorial:ℂ)^2)
      (∫ t, (μ a t:ℂ) * Complex.exp (u*ρ a t + v*conj (ρ a t))) := by
  refine (integral_terms ha u v).prod_fiberwise fun j => ?_
  refine (hasSum_ite_eq j ((u*v)^j / (j.factorial:ℂ)^2)).congr_fun fun k => ?_
  simp only [term]
  erw [integral_const_mul (weight u v (j,k))
    (fun t => (μ a t:ℂ) * (ρ a t ^ j * conj (ρ a t) ^ k)),moment ha]
  by_cases h : j=k
  · subst k
    simp [weight,div_mul_div_comm,mul_pow,sq]
  · simp [h,Ne.symm h]

theorem time_integral (u v : ℂ) :
    (∫ t, (μ a t:ℂ) * Complex.exp (u*ρ a t + v*conj (ρ a t))) =
      ∑' k : ℕ, (u*v)^k / (k.factorial:ℂ)^2 :=
  (time_hasSum ha u v).tsum_eq.symm

end Strichartz.Free.Gauss.OscTime
