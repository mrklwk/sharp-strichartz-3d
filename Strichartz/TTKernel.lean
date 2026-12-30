module

public import Strichartz.TTSection
import all Strichartz.TTSection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The complex inner-product kernel in the duality estimate -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.TimeCut

def kernel (w : ℝ → H) (z : ℝ × ℝ) := ⟪w z.1,w z.2⟫_ℂ

theorem kernel_integrable {w : ℝ → H} (hw : Integrable w) :
    Integrable (kernel w) (volume.prod volume) := by
  exact Integrable.op_fst_snd (op := fun x y : H => ⟪x,y⟫_ℂ) continuous_inner
    ⟨1,by intro x y; simpa using norm_inner_le_norm (𝕜 := ℂ) x y⟩ hw hw

theorem kernel_integral {w : ℝ → H} (hw : Integrable w) :
    (∫ z, kernel w z ∂volume.prod volume) = ⟪∫ t, w t,∫ t, w t⟫_ℂ := by
  rw [integral_prod _ (kernel_integrable hw)]
  calc
    _ = ∫ t, (starRingEnd ℂ) ⟪∫ s, w s,w t⟫_ℂ := by
      apply integral_congr_ae
      exact .of_forall fun t => (integral_inner hw (w t)).trans (inner_conj_symm _ _).symm
    _ = _ := (integral_conj (μ := volume) (f := fun t => ⟪∫ s, w s,w t⟫_ℂ)).trans
      ((congrArg (starRingEnd ℂ) (integral_inner hw (∫ s, w s))).trans (inner_conj_symm _ _))

theorem times_distinct : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume, z.1 ≠ z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact .of_forall (fun t => (volume.ae_ne t).mono fun _ h => h.symm)

theorem flow_inner (t : ℝ) (f u : H) : ⟪flow t f,flow t u⟫_ℂ = ⟪f,u⟫_ℂ :=
  DimFlow.inner_flow t f u

theorem kernel_bound {g : ℝ × R3 → ℂ} (h : TimeCut g) {w : ℝ → H}
    (hw : ∀ t, flow t (w t) = h.testSlice t) (hs : SpaceControl) :
    ∀ᵐ z ∂volume.prod volume, ‖kernel w z‖ ≤ (timeMass g z.1)^(7/10:ℝ) *
      (timeMass g z.2)^(7/10:ℝ) * |z.1-z.2|^(-(3/5):ℝ) := by
  filter_upwards [times_distinct] with z hz
  apply le_trans _ (hs (z.1-z.2) (sub_ne_zero.mpr hz) _ _ _ _ (h.space z.1) (h.space z.2)
    (h.testSlice_ae z.1) (h.testSlice_ae z.2))
  rw [← hw,← hw,← flow_add,sub_add_cancel,flow_inner]
  exact le_rfl

theorem bounded_integrals (hs : SpaceControl) (ht : TimeControl) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ × R3 → ℂ) (h : TimeCut g),
      (∫ z, ‖g z‖^(10/7:ℝ)) ≤ 1 → ∀ w : ℝ → H, Integrable w →
      (∀ t, flow t (w t) = h.testSlice t) → ‖∫ t, w t‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := ht
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  intro g h hm w hi hw
  have he := hb _ h.timeMass_meas (timeMass_nonneg g) h.timeMass_integrable
    (h.timeMass_integral.trans_le hm) _ (kernel_integrable hi).norm (h.kernel_bound hw hs)
  have hn := (norm_integral_le_integral_norm (kernel w) (μ := volume.prod volume)).trans he
  rw [kernel_integral hi,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hn
  exact Real.le_sqrt_of_sq_le hn

end Strichartz.Free.TimeCut
