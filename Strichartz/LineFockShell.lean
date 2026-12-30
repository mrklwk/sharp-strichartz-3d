module

public import Strichartz.LineFockLebesgue
import all Strichartz.LineFockLebesgue
public import Strichartz.SliceCutoff
import all Strichartz.SliceCutoff

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Weighted shell averages at Lebesgue points, including the derivative
of the compactly supported approximation to a level indicator. -/
noncomputable section
open MeasureTheory Real Filter Metric Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model Slice

def Shell (A : ℂ → ℂ) (a : ℝ) :=
  ∀ K : ℝ → ℝ → ℝ, (∀ᶠ r in 𝓝[>] a, Measurable (K r) ∧ (∀ t, 0 ≤ K r t) ∧
    (∀ t, K r t ≤ 2/(r-a)) ∧ (∀ t, t ∉ Ioc a r → K r t = 0) ∧
    (∫ t in Ioc a r, K r t) = 1) →
    Tendsto (fun r => ∫ z, K r (overlap A z) ∂area) (𝓝[>] a) (𝓝 (raw A a))

namespace Admissible
variable {A : ℂ → ℂ} (h : Admissible A)
include h

theorem law_integral {K : ℝ → ℝ} (hK : Measurable K) :
    (∫ z, K (overlap A z) ∂area) = ∫ t, raw A t * K t := by
  haveI := h.sigma
  rw [← integral_map h.continuous.measurable.aemeasurable hK.aestronglyMeasurable]
  exact (integral_toReal_rnDeriv_mul h.ac).symm

theorem shell_error {K : ℝ → ℝ} {a r : ℝ} (ha : 0 < a) (hr : a < r)
    (hm : Measurable K) (hn : ∀ t, 0 ≤ K t) (hb : ∀ t, K t ≤ 2/(r-a))
    (hs : ∀ t, t ∉ Ioc a r → K t = 0) (hi : (∫ t in Ioc a r, K t) = 1) :
    ‖(∫ z, K (overlap A z) ∂area) - raw A a‖ ≤
      2 * ((r-a)⁻¹ * ∫ t in Ioc a r, ‖raw A t - raw A a‖) := by
  have hK : IntegrableOn K (Ioc a r) volume := by
    by_contra h'
    rw [integral_undef h'] at hi
    exact zero_ne_one hi
  have hf := (h.raw_integral ha hr.le).1
  have hu (t : ℝ) : ‖K t‖ ≤ 2/(r-a) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn t)]
    exact hb t
  have hmul : IntegrableOn (fun t => K t * raw A t) (Ioc a r) volume :=
    Integrable.bdd_mul hf hm.aestronglyMeasurable (ae_of_all _ hu)
  have hz : (∫ z, K (overlap A z) ∂area) = ∫ t in Ioc a r, K t * raw A t := by
    rw [h.law_integral hm,setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by rw [hs t ht,zero_mul])]
    simp_rw [mul_comm (K _)]
  have hc : raw A a = ∫ t in Ioc a r, K t * raw A a := by
    rw [integral_mul_const,hi,one_mul]
  rw [hz]
  conv_lhs => rhs; rw [hc]
  rw [← integral_sub hmul (Integrable.mul_const hK _)]
  apply (norm_integral_le_integral_norm _).trans
  rw [← mul_assoc,← div_eq_mul_inv,← integral_const_mul]
  have hi' : IntegrableOn (fun t => raw A t - raw A a) (Ioc a r) volume :=
    hf.sub (integrableOn_const (by simp [Real.volume_Ioc]))
  refine integral_mono (hmul.sub (Integrable.mul_const hK _)).norm
    ((Integrable.norm hi').const_mul _) (fun t => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)

theorem shell_at {a : ℝ} (ha : 0 < a) (hm : RightMean (raw A) a) : Shell A a := by
  intro K hk
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := Tendsto.const_mul (2:ℝ) hm
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun r => norm_nonneg _) ?_ ht
  filter_upwards [hk,self_mem_nhdsWithin] with r h₁ h₂
  obtain ⟨hm,hn,hb,hs,hi⟩ := h₁
  exact h.shell_error ha h₂ hm hn hb hs hi

theorem shell_limit : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), Shell A (level x) := by
  filter_upwards [h.mean_level,ae_restrict_mem measurableSet_Ioo] with x hm hx
  exact h.shell_at (level_pos hx.1) hm

end Admissible

theorem Shell.cutoff_limit {A : ℂ → ℂ} {a : ℝ} (h : Shell A a) :
    Tendsto (fun r => ∫ z, deriv (cutoff a r) (overlap A z) ∂area)
      (𝓝[>] a) (𝓝 (raw A a)) := by
  apply h (fun r => deriv (cutoff a r))
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : a < r := hr
  have hz (t : ℝ) (ht : t ∉ Ioc a r) : deriv (cutoff a r) t = 0 :=
    cutoff_deriv_zero (fun h' => ht (Ioo_subset_Ioc_self h'))
  refine ⟨((cutoff_contDiff a r).continuous_deriv le_rfl).measurable,cutoff_deriv_nonneg hr,
    cutoff_deriv_le hr,hz,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,integral_cutoff_deriv hr]

end Strichartz.Free.Gauss.Line.Fock
