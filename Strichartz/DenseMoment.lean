module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import all Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import all Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Passing an exact quadratic moment from an approximating sequence to its limit

An almost everywhere pointwise limit and an L² Cauchy limit agree by
subsequence extraction. Mixed inner products on the approximating family
supply the Cauchy property in the application to projection formulas.
-/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Strichartz.DenseMoment
variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    {B : ℕ → Ω → ℂ} {b : Ω → ℂ} {u : ℕ → J} {v : J}

theorem of_cauchy {c : ℝ}
    (hm : ∀ n, MemLp (B n) 2 μ)
    (hc : CauchySeq (fun n => (hm n).toLp (B n)))
    (hn : Tendsto (fun n => ‖(hm n).toLp (B n)‖^2) atTop (𝓝 c))
    (hb : ∀ᵐ x ∂μ, Tendsto (fun n => B n x) atTop (𝓝 (b x))) :
    MemLp b 2 μ ∧ (∫ x, ‖b x‖^2 ∂μ) = c := by
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have he : ⇑f =ᵐ[μ] b := by
    filter_upwards [hk',hb,ae_all_iff.mpr (fun n => (hm n).coeFn_toLp)] with x hx hy hz
    apply tendsto_nhds_unique hx
    exact (hy.comp hk.tendsto_atTop).congr' (Eventually.of_forall fun n => (hz (k n)).symm)
  refine ⟨(Lp.memLp f).ae_eq he,?_⟩
  have eq : ‖f‖^2 = c := tendsto_nhds_unique (hf.norm.pow 2) hn
  rw [← eq,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem of_inner_of_memLp
    (hu : Tendsto u atTop (𝓝 v))
    (hm : ∀ n, MemLp (B n) 2 μ)
    (hb : ∀ᵐ x ∂μ, Tendsto (fun n => B n x) atTop (𝓝 (b x)))
    (he : ∀ n m, (∫ x, star (B n x) * B m x ∂μ) = ⟪u n,u m⟫_ℂ) :
    MemLp b 2 μ ∧ (∫ x, ‖b x‖^2 ∂μ) = ‖v‖^2 := by
  let f := fun n => (hm n).toLp (B n)
  have hip (n m) : ⟪f n,f m⟫_ℂ = ⟪u n,u m⟫_ℂ := by
    rw [L2.inner_def,← he n m]
    apply integral_congr_ae
    filter_upwards [(hm n).coeFn_toLp,(hm m).coeFn_toLp] with x hx hy
    unfold f
    rw [hx,hy,RCLike.inner_apply']
    rfl
  have hn (n) : ‖f n‖^2 = ‖u n‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),hip,inner_self_eq_norm_sq]
  have hd (n m) : dist (f n) (f m) = dist (u n) (u m) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_eq_norm,dist_eq_norm,norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),hn,hn,hip]
  have hc : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    simpa only [hd] using Metric.cauchySeq_iff.mp hu.cauchySeq
  exact of_cauchy hm hc ((hu.norm.pow 2).congr' (Eventually.of_forall fun n => (hn n).symm)) hb

theorem of_inner
    (hu : Tendsto u atTop (𝓝 v))
    (hm : ∀ n, Measurable (B n))
    (hb : ∀ᵐ x ∂μ, Tendsto (fun n => B n x) atTop (𝓝 (b x)))
    (hi : ∀ n m, Integrable (fun x => star (B n x) * B m x) μ)
    (he : ∀ n m, (∫ x, star (B n x) * B m x ∂μ) = ⟪u n,u m⟫_ℂ) :
    Integrable (fun x => ‖b x‖^2) μ ∧ (∫ x, ‖b x‖^2 ∂μ) = ‖v‖^2 := by
  have hmem (n) : MemLp (B n) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hm n).aestronglyMeasurable).mpr
    simpa only [norm_mul,norm_star,sq] using (hi n n).norm
  obtain ⟨hb',hc⟩ := of_inner_of_memLp hu hmem hb he
  exact ⟨(memLp_two_iff_integrable_sq_norm hb'.aestronglyMeasurable).mp hb',hc⟩

end Strichartz.DenseMoment
