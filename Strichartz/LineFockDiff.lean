module

public import Strichartz.LineFockDensity
import all Strichartz.LineFockDensity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Distributional derivative in the piecewise level parametrization.
No regular-value theorem is required for absolute continuity. -/
noncomputable section
open MeasureTheory Real Filter Metric Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model

def increment (A : ℂ → ℂ) (x y : ℝ) :=
  IntegrableOn (rate A) (Ioc x y) ∧ (∫ t in Ioc x y, rate A t) =
    levels area (overlap A) x - levels area (overlap A) y

variable {A : ℂ → ℂ} {x y z : ℝ}

theorem increment.trans (h₁ : increment A x y) (h₂ : increment A y z)
    (hxy : x ≤ y) (hyz : y ≤ z) : increment A x z := by
  have i₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr h₁.1
  have i₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hyz).mpr h₂.1
  refine ⟨(i₁.trans i₂).1,?_⟩
  rw [← intervalIntegral.integral_of_le (hxy.trans hyz),
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,
    intervalIntegral.integral_of_le hxy,intervalIntegral.integral_of_le hyz,h₁.2,h₂.2]
  ring

variable (h : Admissible A)
include h

theorem chart (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) (f g : ℝ → ℝ)
    (hc : ContinuousOn f (Icc x y))
    (hd : ∀ t ∈ Ioo x y, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Ioo x y, 0 ≤ g t)
    (he : EqOn level f (Icc x y)) (hj : EqOn jac g (Ioc x y)) :
    increment A x y := by
  have hm := level_mono (show x ∈ Ioc 0 1 from ⟨hx,(hxy.trans_lt hy).le⟩)
    ⟨hx.trans_le hxy,hy.le⟩ hxy
  obtain ⟨hi,ht⟩ := h.raw_integral (level_pos hx) hm
  rw [he (left_mem_Icc.mpr hxy),he (right_mem_Icc.mpr hxy)] at hi ht
  have hi' := (integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg hc hd hp hxy).mpr
    ((integrableOn_Icc_iff_integrableOn_Ioc (by simp)).mpr hi)
  have he' := integral_Icc_deriv_smul_of_deriv_nonneg (g := raw A) hc hd hp hxy
  simp only [smul_eq_mul,integral_Icc_eq_integral_Ioc] at he' hi'
  have ha : rate A =ᵐ[volume.restrict (Ioc x y)] fun t => g t * raw A (f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h₁
    rw [rate,hj h₁,he (Ioc_subset_Icc_self h₁)]
  refine ⟨(hi'.mono_set Ioc_subset_Icc_self).congr ha.symm,?_⟩
  rw [integral_congr_ae ha,he',ht,levels,levels,he (left_mem_Icc.mpr hxy),
    he (right_mem_Icc.mpr hxy)]
  rfl

theorem diff_low (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ u) : increment A x y := by
  refine chart h hx hxy (hy.trans_lt u₁) (fun t => t*exp (1-u)) (fun _ => exp (1-u))
    (by fun_prop) (fun t _ => ?_) (fun _ _ => (exp_pos _).le) ?_ ?_
  · simpa using (hasDerivAt_id' t).mul_const (exp (1-u))
  · intro t ht
    exact if_pos (ht.2.trans hy)
  · intro t ht
    exact if_pos (ht.2.trans hy)

theorem diff_high (hx : u ≤ x) (hxy : x ≤ y) (hy : y < 1) : increment A x y := by
  refine chart h (u₀.trans_le hx) hxy hy (fun t => t*exp (1-t))
    (fun t => (1-t)*exp (1-t)) (by fun_prop) (fun t _ => ?_) ?_ ?_ ?_
  · have ht := hasDerivAt_id' t
    convert ht.mul (ht.const_sub 1).exp using 1
    ring
  · intro t ht
    exact mul_nonneg (sub_nonneg.mpr (ht.2.trans hy).le) (exp_pos _).le
  · intro t ht
    rcases (hx.trans ht.1).eq_or_lt with rfl|h'
    · simp [level]
    · exact if_neg h'.not_ge
  · intro t ht
    exact if_neg (hx.trans_lt ht.1).not_ge

theorem diff (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    IntegrableOn (rate A) (Ioc x y) ∧ (∫ t in Ioc x y, rate A t) =
      levels area (overlap A) x - levels area (overlap A) y := by
  rcases le_total y u with h₁|h₁
  · exact diff_low h hx hxy h₁
  rcases le_total u x with h₂|h₂
  · exact diff_high h h₂ hxy hy
  exact (diff_low h hx h₂ le_rfl).trans (diff_high h le_rfl h₁ hy) h₂ h₁

end Strichartz.Free.Gauss.Line.Fock
