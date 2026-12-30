module

public import Strichartz.BasisSlope
import all Strichartz.BasisSlope
public import Strichartz.BasisLineLow
import all Strichartz.BasisLineLow
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import all Mathlib.Analysis.Normed.Ring.InfiniteSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Identifying continuous representatives by Taylor coefficients

A power series in L² and a pointwise power series with the same values
have matching coefficients almost everywhere. Iterated divided differences
reduce this to compatibility of the derivative with the L² limit.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace Strichartz.Free.Gauss.Line.Fock.Basis

private theorem dslope_ae {g : ℂ → LineH} {f : ℝ → ℂ → ℂ}
    (hg : DifferentiableAt ℂ g 0) (hf : ∀ x, DifferentiableAt ℂ (f x) 0)
    (he : ∀ z, ∀ᵐ x : ℝ ∂volume, g z x = f x z) (z : ℂ) :
    ∀ᵐ x : ℝ ∂volume, dslope g 0 z x = dslope (f x) 0 z := by
  have hs (t : ℂ) : ∀ᵐ x : ℝ ∂volume,
      (t⁻¹ • (g t - g 0)) x = t⁻¹ * (f x t - f x 0) := by
    filter_upwards [Lp.coeFn_smul t⁻¹ (g t - g 0),Lp.coeFn_sub (g t) (g 0),
      he t,he 0] with x hx hy ht h₀
    rw [hx,Pi.smul_apply,smul_eq_mul,hy,Pi.sub_apply,ht,h₀]
  by_cases hz : z = 0
  · subst z
    simp only [dslope_same]
    refine identify (f := fun t : ℂ => t⁻¹ • (g t - g 0))
      (u := fun t x => t⁻¹ * (f x t - f x 0)) ?_ hs ?_
    · simpa only [zero_add] using hg.hasDerivAt.tendsto_slope_zero
    · intro x
      simpa only [zero_add,smul_eq_mul] using (hf x).hasDerivAt.tendsto_slope_zero
  · simp only [dslope_of_ne _ hz,slope_def_module,sub_zero,smul_eq_mul]
    exact hs z

theorem coefficient_ae {g : ℂ → LineH} {f : ℝ → ℂ → ℂ}
    {P : FormalMultilinearSeries ℂ ℂ LineH}
    {Q : ℝ → FormalMultilinearSeries ℂ ℂ ℂ}
    (hg : HasFPowerSeriesAt g P 0) (hf : ∀ x, HasFPowerSeriesAt (f x) (Q x) 0)
    (he : ∀ z, ∀ᵐ x : ℝ ∂volume, g z x = f x z) (n : ℕ) :
    ∀ᵐ x : ℝ ∂volume, P.coeff n x = (Q x).coeff n := by
  induction n generalizing g f P Q with
  | zero =>
    filter_upwards [he 0] with x hx
    simp only [FormalMultilinearSeries.coeff,hg.coeff_zero,(hf x).coeff_zero,hx]
  | succ n ih =>
    have ht := ih hg.has_fpower_series_dslope_fslope
      (fun x => (hf x).has_fpower_series_dslope_fslope)
      (dslope_ae hg.hasDerivAt.differentiableAt
        (fun x => (hf x).hasDerivAt.differentiableAt) he)
    simpa only [FormalMultilinearSeries.coeff_fslope] using ht

def quadCoeff (b : ℂ) (n : ℕ) :=
  if n % 2 = 0 then b^(n/2) / (↑(n/2).factorial:ℂ) else 0

theorem quad_even (b : ℂ) (j : ℕ) :
    quadCoeff b (2*j) = b^j / j.factorial := by simp [quadCoeff]

theorem quad_odd (b : ℂ) (j : ℕ) :
    quadCoeff b (2*j+1) = 0 := by simp [quadCoeff]

def tracePoly (a b : ℂ) (n : ℕ) :=
  ∑ i ∈ range (n+1), a^i / (i.factorial:ℂ) * quadCoeff b (n-i)

theorem tracePoly_zero (b : ℂ) (n : ℕ) : tracePoly 0 b n = quadCoeff b n := by
  rw [tracePoly,sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    rw [zero_pow hi,zero_div,zero_mul]

private theorem e_sum (z : ℂ) :
    HasSum (fun n : ℕ => z^n / n.factorial) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private theorem quad_sum (b z : ℂ) :
    HasSum (fun n : ℕ => z^n * quadCoeff b n) (Complex.exp (b*z^2)) := by
  have hi : Function.Injective (fun j : ℕ => 2*j) := by intro i j h; dsimp only at h; omega
  apply (hi.hasSum_iff (f := fun n => z^n * quadCoeff b n) ?_).mp
  · refine (e_sum _).congr_fun fun j => ?_
    rw [Function.comp_apply,quad_even,mul_pow,pow_mul]
    ring
  · intro n hn
    have h : n%2 ≠ 0 := fun h => hn ⟨n/2,by dsimp only; omega⟩
    simp [quadCoeff,h]

theorem trace_series (C a b : ℂ) : HasFPowerSeriesAt
    (fun z : ℂ => C * Complex.exp (a*z + b*z^2))
    (FormalMultilinearSeries.ofScalars ℂ (fun n => C * tracePoly a b n)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  refine .of_forall fun z => ?_
  have he := e_sum (a*z)
  have hq := quad_sum b z
  have hh := hasSum_sum_range_mul_of_summable_norm he.summable.norm hq.summable.norm
  rw [he.tsum_eq,hq.tsum_eq] at hh
  rw [zero_add,Complex.exp_add]
  refine (hh.mul_left C).congr_fun fun n => ?_
  rw [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,tracePoly,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_pow,show z ^ n = z ^ (n-i) * z ^ i by
      rw [← pow_add,Nat.sub_add_cancel (mem_range_succ_iff.mp hi)]]
  ring

end Strichartz.Free.Gauss.Line.Fock.Basis
