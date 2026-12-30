module

public import Strichartz.Propagator
import all Strichartz.Propagator
public import Strichartz.TTData
import all Strichartz.TTData

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The scalar Schrödinger kernel as a bilinear form on spatial tests -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ENNReal
namespace Strichartz.Free.SpaceKernel
variable {u v : R3 → ℂ} {f g : H} {r : ℝ}

theorem mem (hu : SpaceCut u) (p : ℝ≥0∞) : MemLp u p volume := by
  obtain ⟨b,hb,he⟩ := hu.large
  apply (memLp_indicator_const p (measurableSet_support hu.meas).nullMeasurableSet b (Or.inr hu.finite.ne)).mono'
    hu.meas.aestronglyMeasurable
  filter_upwards with x
  by_cases h : u x = 0
  · simp [Function.support,h]
  · rw [Set.indicator_of_mem (show x ∈ Function.support u from h)]
    exact he x

theorem integ (hu : SpaceCut u) : Integrable u := memLp_one_iff_integrable.mp (mem hu 1)

theorem star_cut (hu : SpaceCut u) : SpaceCut (fun x => star (u x)) := by
  refine ⟨continuous_star.measurable.comp hu.meas,?_,?_,?_⟩
  · obtain ⟨a,ha,h⟩ := hu.small
    exact ⟨a,ha,fun x hx => by simpa using h x (by simpa using hx)⟩
  · obtain ⟨b,hb,h⟩ := hu.large
    exact ⟨b,hb,fun x => by simpa using h x⟩
  · have he : Function.support (fun x => star (u x)) = Function.support u := by
      ext x
      simp [Function.mem_support]
    rw [he]
    exact hu.finite

def K (r : ℝ) (z : R3 × R3) := kernel r (z.1-z.2)

theorem meas (r : ℝ) : Measurable (K r) :=
  ((kernel_continuous r).comp (continuous_fst.sub continuous_snd)).measurable

theorem formula (hr : r ≠ 0) (hu : SpaceCut u) (hv : SpaceCut v)
    (hf : ⇑f =ᵐ[volume] fun x => star (u x)) (hg : ⇑g =ᵐ[volume] v) :
    (∫ z, K r z * u z.1 * v z.2 ∂volume.prod volume) = ⟪f,flow r g⟫_ℂ := by
  have hi : Integrable (fun z => K r z * u z.1 * v z.2) (volume.prod volume) := by
    apply (((integ hu).norm.mul_prod (integ hv).norm).const_mul (dispersive r)).mono'
      (((meas r).mul (hu.meas.comp measurable_fst)).mul
        (hv.meas.comp measurable_snd)).aestronglyMeasurable
    filter_upwards with z
    simp only [Pi.mul_apply,Function.comp_apply,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (heatKernel_le hr le_rfl _) (norm_nonneg _)) (norm_nonneg _)
  rw [integral_prod _ hi,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,flow_kernel r hr g ((integ hv).congr hg.symm)] with x hx he
  rw [RCLike.inner_apply',hx,he]
  simp only [Complex.star_def,starRingEnd_self_apply]
  refine Eq.trans ?_ (integral_const_mul (μ := volume) (u x) (fun y => kernel r (x-y) * g y))
  apply integral_congr_ae
  filter_upwards [hg] with y hy
  simp only [K,hy]
  ring

theorem sqrt_norm {w : R3 → ℂ} (hw : ⇑f =ᵐ[volume] w) :
    √(∫ x, ‖w x‖^2) = ‖f‖ := by
  have h : ‖f‖^2 = ∫ x, ‖w x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [real_inner_self_eq_norm_sq,hx]
  rw [← h,sqrt_sq (norm_nonneg _)]

theorem bound (hr : r ≠ 0) (u v : R3 → ℂ) (hu : SpaceCut u) (hv : SpaceCut v) :
    ‖∫ z, K r z * u z.1 * v z.2 ∂volume.prod volume‖ ≤
      √(∫ x, ‖u x‖^2) * √(∫ x, ‖v x‖^2) := by
  let f := (mem (star_cut hu) 2).toLp _
  let g := (mem hv 2).toLp _
  have hf : ⇑f =ᵐ[volume] fun x => star (u x) := (mem (star_cut hu) 2).coeFn_toLp
  have hg : ⇑g =ᵐ[volume] v := (mem hv 2).coeFn_toLp
  have he := sqrt_norm hf
  simp only [norm_star] at he
  rw [formula hr hu hv hf hg,he,sqrt_norm hg]
  exact (norm_inner_le_norm f (flow r g)).trans (by rw [flow_norm])

end Strichartz.Free.SpaceKernel
