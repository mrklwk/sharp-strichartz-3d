module

public import Strichartz.TTMeas
import all Strichartz.TTMeas
public import Strichartz.TTKernel
import all Strichartz.TTKernel
public import Strichartz.TTTestPair
import all Strichartz.TTTestPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The spacetime dual estimate from spatial dispersion and the time kernel -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free

theorem TimeCut.dual_pairing {g : ℝ × R3 → ℂ} (h : TimeCut g) (f : H) :
    (∫ z, star (g z) * rep f z) = ⟪∫ t, h.backward t,f⟫_ℂ := by
  rw [Measure.volume_eq_prod,integral_prod _ (h.pairing_int f)]
  calc
    _ = ∫ t, (starRingEnd ℂ) ⟪f,h.backward t⟫_ℂ := by
      apply integral_congr_ae
      refine .of_forall fun t => ?_
      change (∫ x, star (g (t,x)) * rep f (t,x)) = (starRingEnd ℂ) ⟪f,h.backward t⟫_ℂ
      rw [inner_conj_symm,← TimeCut.flow_inner t,h.flow_backward,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [h.testSlice_ae t,
        (Strichartz.Space.spacetimeVersion (continuous_flow f)).choose_spec.2 t] with x hx he
      change rep f (t,x) = flow t f x at he
      rw [RCLike.inner_apply,hx,he]
      exact mul_comm _ _
    _ = _ := (integral_conj (μ := volume) (f := fun t => ⟪f,h.backward t⟫_ℂ)).trans
      ((congrArg (starRingEnd ℂ) (integral_inner h.backward_integrable f)).trans
        (inner_conj_symm _ _))

theorem dual_of_controls (hs : SpaceControl) (ht : TimeControl) : DualControl := by
  obtain ⟨C,hC,hb⟩ := TimeCut.bounded_integrals hs ht
  refine ⟨C,hC,?_⟩
  intro f g h hm
  rw [h.dual_pairing f]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_right (hb g h hm _ h.backward_integrable h.flow_backward)
      (norm_nonneg _))

end Strichartz.Free
