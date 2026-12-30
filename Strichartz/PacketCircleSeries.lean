module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import all Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Exponential
import all Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import all Mathlib.Analysis.Normed.Ring.InfiniteSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss

/-! The diagonal of a product of two exponential series can be integrated
whenever monomials of distinct degree are orthogonal. We first supply
absolute convergence on the full product, before passing to the diagonal. -/

theorem quadratic_circle_summable (a b : ℝ) :
    Summable (fun j : ℕ => (a * b)^j / (j.factorial : ℝ)^2) := by
  have hs := summable_mul_of_summable_norm (NormedSpace.norm_expSeries_div_summable a)
    (NormedSpace.norm_expSeries_div_summable b)
  have hd := hs.comp_injective (i := fun j : ℕ => (j, j)) (by
    intro j k h
    exact congrArg Prod.fst h)
  simpa only [Function.comp_def, div_mul_div_comm, mul_pow, sq] using hd

theorem quadratic_circle_absolute (a b : ℝ) :
    Summable (fun j : ℕ => |(a * b)^j / (j.factorial : ℝ)^2|) := by
  simpa only [Real.norm_eq_abs] using (quadratic_circle_summable a b).norm

private def doubleTaylor (a b : ℝ) (z : ℝ → ℂ) (jk : ℕ × ℕ) (θ : ℝ) : ℂ :=
  ((-(a:ℂ) * z θ)^jk.1 / ↑jk.1.factorial) *
    ((-(b:ℂ) * conj (z θ))^jk.2 / ↑jk.2.factorial)

private theorem complexExpSeries (x : ℂ) :
    HasSum (fun j : ℕ => x^j / ↑j.factorial) (Complex.exp x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem complexExpSeries_summable (x : ℂ) :
    Summable (fun j : ℕ => ‖x^j / (↑j.factorial:ℂ)‖) :=
  (complexExpSeries x).summable.norm

private theorem doubleTaylor_hasSum (a b : ℝ) (z : ℝ → ℂ) (θ : ℝ) :
    HasSum (fun jk => doubleTaylor a b z jk θ)
      (Complex.exp (-(↑a * z θ + ↑b * conj (z θ)))) := by
  rw [neg_add, ← neg_mul, ← neg_mul, Complex.exp_add]
  let x := -(a:ℂ) * z θ
  let y := -(b:ℂ) * conj (z θ)
  have hx := complexExpSeries x
  have hy := complexExpSeries y
  have hxy := summable_mul_of_summable_norm (complexExpSeries_summable x)
      (complexExpSeries_summable y)
  have h := hx.mul hy hxy
  exact h

private theorem doubleTaylor_integral_hasSum {μ : Measure ℝ} [IsFiniteMeasure μ]
    (a b : ℝ) {z : ℝ → ℂ} (hz : Continuous z) (hn : ∀ θ, ‖z θ‖ = 1) :
    HasSum (fun jk => ∫ θ, doubleTaylor a b z jk θ ∂μ)
      (∫ θ, Complex.exp (-(↑a * z θ + ↑b * conj (z θ))) ∂μ) := by
  let B : ℕ × ℕ → ℝ := fun jk =>
    ‖(a:ℂ)^jk.1 / ↑jk.1.factorial‖ * ‖(b:ℂ)^jk.2 / ↑jk.2.factorial‖
  have hB : Summable B :=
    (complexExpSeries_summable (a:ℂ)).mul_of_nonneg
      (complexExpSeries_summable (b:ℂ))
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  refine hasSum_integral_of_dominated_convergence (F := doubleTaylor a b z)
    (fun jk _ => B jk) ?_ ?_ (.of_forall fun _ => hB)
    (integrable_const _) (.of_forall (doubleTaylor_hasSum a b z))
  · intro jk
    have hc : Continuous (doubleTaylor a b z jk) := by unfold doubleTaylor; fun_prop
    exact hc.aestronglyMeasurable
  · intro jk
    refine .of_forall fun θ => ?_
    simp only [doubleTaylor, B, norm_mul, norm_div, norm_pow, norm_neg,
      Complex.norm_conj, hn, mul_one, le_refl]

/-- Each monomial of the angular variable has the same squared norm π.
Consequently only the diagonal terms of the two Taylor expansions survive. -/
theorem orthogonal_exp_hasSum {μ : Measure ℝ} [IsFiniteMeasure μ]
    (a b : ℝ) {z : ℝ → ℂ} (hz : Continuous z) (hn : ∀ θ, ‖z θ‖ = 1)
    (horth : ∀ j k : ℕ, (∫ θ, z θ ^ j * conj (z θ) ^ k ∂μ) =
      if j = k then (π:ℂ) else 0) :
    HasSum (fun j : ℕ => (π:ℂ) * ↑((a*b)^j / (j.factorial:ℝ)^2))
      (∫ θ, Complex.exp (-(↑a * z θ + ↑b * conj (z θ))) ∂μ) := by
  have hint (j k : ℕ) : (∫ θ, doubleTaylor a b z (j,k) θ ∂μ) =
      if k = j then (π:ℂ) * ↑((a*b)^j / (j.factorial:ℝ)^2) else 0 := by
    have he : doubleTaylor a b z (j,k) = fun θ =>
        ((-(a:ℂ))^j / ↑j.factorial * ((-(b:ℂ))^k / ↑k.factorial)) *
          (z θ ^ j * conj (z θ) ^ k) := by
      funext θ
      simp only [doubleTaylor, mul_pow]
      ring
    simp only [he]
    erw [integral_const_mul (L := ℂ) _ (fun θ => z θ ^ j * conj (z θ) ^ k), horth]
    by_cases hk : k = j
    · subst k
      rw [if_pos rfl, if_pos rfl, div_mul_div_comm, ← mul_pow, neg_mul_neg]
      push_cast
      ring
    · simp [hk, Ne.symm hk]
  refine (doubleTaylor_integral_hasSum (μ := μ) a b hz hn).prod_fiberwise ?_
  intro j
  simp_rw [hint]
  exact hasSum_ite_eq j _

end Strichartz.Free.Gauss
