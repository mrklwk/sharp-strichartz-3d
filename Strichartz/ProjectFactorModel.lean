module

public import Strichartz.Projection
import all Strichartz.Projection
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The model level distribution
Use a linear parametrization of the low levels and the Schwarz–Pick
parametrization of the high levels. All integrals are evaluated exactly. -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Projection.Model

theorem u₀ : 0 < u := by norm_num [u]
theorem u₁ : u < 1 := by norm_num [u]

def K := (1-u)/u
def L := K*(1-u)+log u
def low (x : ℝ) := exp (1-u)*(L-log x)
def high (x : ℝ) := K*(1-x)^2*exp (1-x)
def level (x : ℝ) := if x ≤ u then x*exp (1-u) else x*exp (1-x)
def jac (x : ℝ) := if x ≤ u then exp (1-u) else (1-x)*exp (1-x)
def model (x : ℝ) := if x ≤ u then low x else high x

theorem cont_log (c : ℝ) : Continuous (fun x => x*(c-log x)) := by
  simp_rw [mul_sub]
  exact (continuous_id.mul continuous_const).sub Real.continuous_mul_log

theorem low_int : IntervalIntegrable low volume 0 u :=
  ((intervalIntegrable_const (c := L)).sub intervalIntegral.intervalIntegrable_log').const_mul _

theorem low_area : (∫ x in 0..u, low x) = exp (1-u)*u*(K*(1-u)+1) := by
  let P := fun x => exp (1-u)*(x*((L+1)-log x))
  have hc : Continuous P := continuous_const.mul (cont_log _)
  have hd (x : ℝ) (hx : x ∈ Ioo 0 u) : HasDerivAt P (low x) x := by
    have hn := hx.1.ne'
    convert (((hasDerivAt_id' x).mul ((Real.hasDerivAt_log hn).const_sub (L+1))).const_mul
      (exp (1-u))) using 1
    unfold low
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u₀.le hc.continuousOn hd low_int]
  unfold P L
  ring

theorem low_moment_int :
    IntervalIntegrable (fun x => x*exp (1-u)*low x) volume 0 u := by
  apply Continuous.intervalIntegrable
  unfold low
  simp_rw [show ∀ x : ℝ, x*exp (1-u)*(exp (1-u)*(L-log x)) = exp (1-u)^2*(x*(L-log x))
    from fun x => by ring]
  exact continuous_const.mul (cont_log _)

theorem low_moment : (∫ x in 0..u, x*exp (1-u)*low x) =
    exp (1-u)^2*u^2*(K*(1-u)/2+1/4) := by
  let P := fun x => exp (1-u)^2/2*x*(x*((L+1/2)-log x))
  have hc : Continuous P := (continuous_const.mul continuous_id).mul (cont_log _)
  have hd (x : ℝ) (hx : x ∈ Ioo 0 u) : HasDerivAt P (x*exp (1-u)*low x) x := by
    have hn := hx.1.ne'
    convert (((hasDerivAt_id' x).const_mul (exp (1-u)^2/2)).mul
      ((hasDerivAt_id' x).mul ((Real.hasDerivAt_log hn).const_sub (L+1/2)))) using 1
    unfold low
    simp only [Pi.mul_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u₀.le hc.continuousOn hd low_moment_int]
  unfold P L
  ring

theorem high_int : IntervalIntegrable high volume u 1 :=
  (show Continuous high by unfold high; fun_prop).intervalIntegrable _ _

theorem high_area : (∫ x in u..1, high x) = K*((u^2+1)*exp (1-u)-2) := by
  let P := fun x => -K*(x^2+1)*exp (1-x)
  have hd (x : ℝ) (_ : x ∈ uIcc u 1) : HasDerivAt P (high x) x := by
    have h := hasDerivAt_id' x
    convert (((h.pow 2).add_const 1).const_mul (-K)).mul (h.const_sub 1).exp using 1
    unfold high
    simp only [Pi.pow_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd high_int]
  simp only [P,sub_self,exp_zero]
  ring

theorem high_moment_int :
    IntervalIntegrable (fun x => x*exp (1-x)*high x) volume u 1 :=
  (show Continuous (fun x => x*exp (1-x)*high x) by unfold high; fun_prop).intervalIntegrable _ _

theorem high_moment : (∫ x in u..1, x*exp (1-x)*high x) =
    K*((4*u^3-2*u^2+2*u+1)*exp (2-2*u)-5)/8 := by
  let P := fun x => K/8*(((-4:ℝ)*x^3-(-2:ℝ)*x^2)-2*x-1)*exp (2-2*x)
  have hd (x : ℝ) (_ : x ∈ uIcc u 1) : HasDerivAt P (x*exp (1-x)*high x) x := by
    have h := hasDerivAt_id' x
    convert ((((((h.pow 3).const_mul (-4:ℝ)).sub ((h.pow 2).const_mul (-2:ℝ))).sub
      (h.const_mul 2)).sub_const 1).const_mul (K/8)).mul
      ((h.const_mul 2).const_sub 2).exp using 1
    unfold high
    simp only [Pi.pow_apply,Pi.sub_apply]
    rw [show (2:ℝ)-2*x=(1-x)+(1-x) by ring,exp_add]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd high_moment_int]
  simp only [P,mul_one,sub_self,exp_zero]
  ring


private theorem split_integral {f g h : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 u)
    (hg : IntervalIntegrable g volume u 1)
    (hl : ∀ x, x ≤ u → h x = f x) (hr : ∀ x, u < x → h x = g x) :
    IntegrableOn h (Ioc 0 1) ∧
      (∫ x in Ioc 0 1, h x) = (∫ x in 0..u, f x)+(∫ x in u..1, g x) := by
  have e₁ : h =ᵐ[volume.restrict (Ioc 0 u)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hl _ hx.2
  have e₂ : h =ᵐ[volume.restrict (Ioc u 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hr _ hx.1
  have i₁ : IntervalIntegrable h volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le u₀.le).mpr (hf.1.congr e₁.symm)
  have i₂ : IntervalIntegrable h volume u 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le u₁.le).mpr (hg.1.congr e₂.symm)
  refine ⟨(i₁.trans i₂).1,?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,
    intervalIntegral.integral_of_le u₀.le,intervalIntegral.integral_of_le u₁.le,
    intervalIntegral.integral_of_le u₀.le,intervalIntegral.integral_of_le u₁.le,
    integral_congr_ae e₁,integral_congr_ae e₂]

theorem model_area : IntegrableOn model (Ioc 0 1) ∧
    1/b < ∫ x in Ioc 0 1, model x := by
  obtain ⟨hi,he⟩ := split_integral (h := model) low_int high_int
    (fun x hx => if_pos hx) (fun x hx => if_neg hx.not_ge)
  refine ⟨hi,?_⟩
  rw [he,low_area,high_area]
  apply area.trans_eq
  unfold K
  have hu := u₀
  field_simp
  ring

theorem model_moment : IntegrableOn (fun x => level x*model x) (Ioc 0 1) ∧
    4*b^2*(∫ x in Ioc 0 1, level x*model x) = modelMass := by
  obtain ⟨hi,he⟩ := split_integral (h := fun x => level x*model x) low_moment_int high_moment_int
    (fun x hx => by simp only [level,model,if_pos hx])
    (fun x hx => by simp only [level,model,if_neg hx.not_ge])
  refine ⟨hi,?_⟩
  rw [he,low_moment,high_moment]
  unfold modelMass K
  rw [show (2:ℝ)-2*u=(1-u)+(1-u) by ring,exp_add]
  have hu := u₀
  field_simp
  ring

end Strichartz.Projection.Model
