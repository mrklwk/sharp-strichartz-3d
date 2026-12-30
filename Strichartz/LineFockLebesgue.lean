module

public import Strichartz.LineFockDiff
import all Strichartz.LineFockDiff
public import Mathlib.MeasureTheory.Covering.OneDim
import all Mathlib.MeasureTheory.Covering.OneDim

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The overlap distribution is continuous at every positive height.
At almost every level, the right-hand shell averages of its density
converge in mean to the value at that level. -/
noncomputable section
open MeasureTheory Real Filter Metric Set IsUnifLocDoublingMeasure
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model

theorem level_ae {p : ℝ → Prop} (hp : ∀ᵐ t ∂(volume : Measure ℝ), p t) :
    ∀ᵐ x ∂(volume : Measure ℝ), p (level x) := by
  rw [ae_iff] at hp
  let f := fun t : ℝ => t*exp (1-u)
  let g := fun t : ℝ => t*exp (1-t)
  have hf (x : ℝ) : AnalyticAt ℝ f x := analyticAt_id.mul analyticAt_const
  have hg (x : ℝ) : AnalyticAt ℝ g x :=
    analyticAt_id.mul (analyticAt_rexp.comp (analyticAt_const.sub analyticAt_id))
  have hf' : ¬ ∀ z, deriv f z = 0 := by
    intro h
    have he := is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt) h 0 1
    simp [f] at he
    exact (exp_pos _).ne he
  have hg' : ¬ ∀ z, deriv g z = 0 := by
    intro h
    have he := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) h 0 1
    simp [g] at he
  filter_upwards [real_preimage_null hf hf' hp,real_preimage_null hg hg' hp] with x h₁ h₂
  rw [level]
  split
  · exact not_not.mp h₁
  · exact not_not.mp h₂

def RightMean (f : ℝ → ℝ) (a : ℝ) :=
  Tendsto (fun r => (r-a)⁻¹ * ∫ t in Ioc a r, ‖f t - f a‖) (𝓝[>] a) (𝓝 0)

theorem mean_ae {f : ℝ → ℝ} (hi : Integrable f volume) :
    ∀ᵐ a ∂(volume : Measure ℝ), RightMean f a := by
  filter_upwards [(vitaliFamily volume 1).ae_tendsto_average_norm_sub hi.locallyIntegrable]
    with a ha
  refine (ha.comp (Real.tendsto_Icc_vitaliFamily_right a)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : a < r := hr
  simp only [Function.comp_apply,setAverage_eq,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr h.le),smul_eq_mul,integral_Icc_eq_integral_Ioc]

theorem RightMean.above {f : ℝ → ℝ} {x a : ℝ} (hx : x ≤ a)
    (h : RightMean ((Ici x).indicator f) a) : RightMean f a := by
  refine Tendsto.congr' (.of_forall fun r => ?_) h
  have he : ∀ᵐ t ∂volume.restrict (Ioc a r), (Ici x).indicator f t = f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact indicator_of_mem (show t ∈ Ici x from hx.trans ht.1.le) _
  rw [indicator_of_mem (show a ∈ Ici x from hx)]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [ht]

namespace Admissible
variable {A : ℂ → ℂ} (h : Admissible A)
include h

theorem tail_continuous {a : ℝ} (ha : 0 < a) : ContinuousAt (tail A) a := by
  have hm : Icc (a/2) (a+1) ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have hi : IntegrableOn (raw A) (Icc (a/2) (a+1)) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).mpr
      (h.raw_integral (by linarith : 0 < a/2) (by linarith : a/2 ≤ a+1)).1
  have hc := ((intervalIntegral.continuousOn_primitive hi) a (mem_of_mem_nhds hm)).continuousAt hm
  refine ContinuousAt.congr (continuousAt_const.sub hc : ContinuousAt (fun t => tail A (a/2) - ∫ z in Ioc (a/2) t, raw A z) a) ?_
  filter_upwards [hm] with t ht
  have he := (h.raw_integral (by linarith : 0 < a/2) ht.1).2
  change tail A (a/2) - (∫ z in Ioc (a/2) t, raw A z) = tail A t
  rw [he,sub_sub_cancel]

theorem raw_mean : ∀ᵐ a ∂(volume : Measure ℝ), 0 < a → RightMean (raw A) a := by
  have hi (n : ℕ) : Integrable ((Ici ((n:ℝ)+1)⁻¹).indicator (raw A)) volume :=
    (show IntegrableOn (raw A) (Ici ((n:ℝ)+1)⁻¹) volume from
      Measure.integrableOn_toReal_rnDeriv (h.finite_upper (by positivity)).ne).integrable_indicator
        measurableSet_Ici
  filter_upwards [ae_all_iff.mpr (fun n => mean_ae (hi n))] with a ha
  intro ha'
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ha'
  rw [one_div] at hn
  exact (ha n).above hn.le

theorem mean_level : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), RightMean (raw A) (level x) := by
  filter_upwards [ae_restrict_of_ae (level_ae h.raw_mean),ae_restrict_mem measurableSet_Ioo]
    with x hx ht
  exact hx (level_pos ht.1)

end Admissible
end Strichartz.Free.Gauss.Line.Fock
