module

public import Strichartz.ProductL2
import all Strichartz.ProductL2

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Restricting tensor expansions to a measurable slab -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.ProductL2
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {S : Set α}

private def restrictVec (hS : MeasurableSet S) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp _

private theorem restrictVec_ae (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, restrictVec hS f x = S.indicator f x :=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp

@[no_expose] def localize (μ : Measure α) (hS : MeasurableSet S) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := restrictVec hS
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [restrictVec_ae hS (f+g),Lp.coeFn_add f g,
          Lp.coeFn_add (restrictVec hS f) (restrictVec hS g),
          restrictVec_ae hS f,restrictVec_ae hS g] with x hx hf hg ha hb
        rw [hx,hg,Pi.add_apply,ha,hb]
        by_cases h : x ∈ S
        · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,Set.indicator_of_mem h,hf,Pi.add_apply]
        · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,Set.indicator_of_notMem h,add_zero]
      map_smul' := by
        intro c f
        change restrictVec hS (c • f) = c • restrictVec hS f
        apply Lp.ext
        filter_upwards [restrictVec_ae hS (c • f),Lp.coeFn_smul c f,
          Lp.coeFn_smul c (restrictVec hS f),restrictVec_ae hS f] with x hx hf hg ha
        rw [hx,hg,Pi.smul_apply,ha]
        by_cases h : x ∈ S <;> simp [h,hf] } 1 (by
      intro f
      rw [one_mul]
      change ‖restrictVec hS f‖ ≤ ‖f‖
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [restrictVec_ae hS f] with x hx
      by_cases h : x ∈ S <;> simp [hx,h])

theorem localize_ae (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, localize μ hS f x = S.indicator f x := restrictVec_ae hS f

theorem localize_sq (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    ‖localize μ hS f‖^2 = ∫ x in S, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [localize_ae hS f] with x hx
  by_cases h : x ∈ S <;> simp [hx,h]

theorem localize_tensor {B : Set β} (hB : MeasurableSet B) (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    localize (μ.prod ν) (measurable_snd hB) (tensor u v) = tensor u (localize ν hB v) := by
  apply Lp.ext
  filter_upwards [localize_ae (measurable_snd hB) (tensor u v),tensor_ae u v,
    tensor_ae u (localize ν hB v),Measure.quasiMeasurePreserving_snd.ae (localize_ae hB v)]
    with z hz ht hu hv
  rw [hz,hu,hv]
  by_cases h : z.2 ∈ B <;> simp [h,ht]

end Strichartz.ProductL2
