module

public import Strichartz.ProjectFactorCoarea
import all Strichartz.ProjectFactorCoarea
public import Mathlib.MeasureTheory.Integral.Layercake
import all Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import all Mathlib.MeasureTheory.Function.JacobianOneDim

import all Mathlib.Basic.Real.Basic
import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exact layer-cake integrals in the regular-level coordinates -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Projection.Model

private theorem change {f f' g : ℝ → ℝ} {a c : ℝ}
    (ha : a ≤ c) (hf : ContinuousOn f (Icc a c))
    (hd : ∀ x ∈ Ioo a c, HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Ioo a c, 0 ≤ f' x)
    (hg : IntegrableOn g (Ioc (f a) (f c))) :
    IntegrableOn (fun x => f' x*g (f x)) (Ioc a c) ∧
    (∫ x in Ioc a c, f' x*g (f x)) = ∫ y in Ioc (f a) (f c), g y := by
  have hi := (integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg hf hd hp ha).mpr
    ((integrableOn_Icc_iff_integrableOn_Ioc (by simp)).mpr hg)
  have he := integral_Icc_deriv_smul_of_deriv_nonneg (g := g) hf hd hp ha
  simp only [smul_eq_mul,integral_Icc_eq_integral_Ioc] at he
  exact ⟨hi.mono_set Ioc_subset_Icc_self,he⟩

theorem substitute {q q' g : ℝ → ℝ}
    (hq : ∀ x, HasDerivAt q (q' x) x)
    (hp : ∀ x, 0 ≤ x → 0 ≤ q' x)
    (h₀ : q 0 = 0) (h₁ : q 1 = 1)
    (hg : IntegrableOn g (Ioc 0 1)) :
    IntegrableOn (fun x => q' (level x)*jac x*g (q (level x))) (Ioc 0 1) ∧
    (∫ x in Ioc 0 1, q' (level x)*jac x*g (q (level x))) = ∫ y in Ioc 0 1, g y := by
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun x => (hq x).continuousAt
  have hm : MonotoneOn q (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hqc.continuousOn
    · exact fun x _ => (hq x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hq x).deriv]
      exact hp x (interior_subset hx).1
  have hu : u ∈ Ioc 0 1 := ⟨u₀,u₁.le⟩
  have hz : u*exp (1-u) ∈ Icc 0 1 := ⟨mul_nonneg u₀.le (exp_pos _).le,by
    simpa only [level,if_pos le_rfl] using level_le_one hu⟩
  have hz' : q (u*exp (1-u)) ∈ Icc 0 1 := by
    constructor
    · exact h₀ ▸ hm (left_mem_Icc.mpr zero_le_one) hz hz.1
    · exact (hm hz (right_mem_Icc.mpr zero_le_one) hz.2).trans_eq h₁
  have i₁ := hg.mono_set (Ioc_subset_Ioc le_rfl hz'.2)
  have i₂ := hg.mono_set (Ioc_subset_Ioc hz'.1 le_rfl)
  have h₃ : IntegrableOn g (Ioc (q (0*exp (1-u))) (q (u*exp (1-u)))) := by
    simpa only [zero_mul,h₀] using i₁
  have h₄ : IntegrableOn g (Ioc (q (u*exp (1-u))) (q (1*exp (1-1)))) := by
    simpa only [sub_self,exp_zero,mul_one,h₁] using i₂
  obtain ⟨ia,ea⟩ := change (f := fun x => q (x*exp (1-u))) (f' := fun x =>
      q' (x*exp (1-u))*exp (1-u)) u₀.le (by fun_prop) (by
        intro x hx
        simpa only [one_mul] using! (hq (x*exp (1-u))).comp x
          ((hasDerivAt_id' x).mul_const (exp (1-u))))
      (fun x hx => mul_nonneg (hp _ (mul_nonneg hx.1.le (exp_pos _).le)) (exp_pos _).le) h₃
  obtain ⟨ib,eb⟩ := change (f := fun x => q (x*exp (1-x))) (f' := fun x =>
      q' (x*exp (1-x))*((1-x)*exp (1-x))) u₁.le (by fun_prop) (by
        intro x hx
        have h := hasDerivAt_id' x
        convert (hq (x*exp (1-x))).comp x (h.mul (h.const_sub 1).exp) using 1 <;> try rfl
        ring) (fun x hx => mul_nonneg (hp _ (mul_nonneg (u₀.trans hx.1).le (exp_pos _).le))
          (mul_nonneg (sub_nonneg.mpr hx.2.le) (exp_pos _).le)) h₄
  let F := fun x => q' (level x)*jac x*g (q (level x))
  have e₁ : F =ᵐ[volume.restrict (Ioc 0 u)] (fun x =>
      q' (x*exp (1-u))*exp (1-u)*g (q (x*exp (1-u)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [F,level,jac,if_pos hx.2]
  have e₂ : F =ᵐ[volume.restrict (Ioc u 1)] (fun x =>
      q' (x*exp (1-x))*((1-x)*exp (1-x))*g (q (x*exp (1-x)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [F,level,jac,if_neg hx.1.not_ge]
  have j₁ : IntervalIntegrable F volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le u₀.le).mpr (ia.congr e₁.symm)
  have j₂ : IntervalIntegrable F volume u 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le u₁.le).mpr (ib.congr e₂.symm)
  refine ⟨(j₁.trans j₂).1,?_⟩
  simp only [zero_mul,h₀,sub_self,exp_zero,mul_one,h₁] at ea eb
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals j₁ j₂,
    intervalIntegral.integral_of_le u₀.le,intervalIntegral.integral_of_le u₁.le,
    integral_congr_ae e₁,integral_congr_ae e₂,ea,eb,← intervalIntegral.integral_of_le hz'.1,
    ← intervalIntegral.integral_of_le hz'.2,
    intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz'.1).mpr i₁)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz'.2).mpr i₂),
    intervalIntegral.integral_of_le zero_le_one]

end Strichartz.Projection.Model
