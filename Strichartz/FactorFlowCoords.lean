module

public import Strichartz.FreeGroup
import all Strichartz.FreeGroup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Plane and line coordinates as a Hilbert space isometry -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free

abbrev PlaneH := Lp ℂ 2 (volume : Measure Plane₂)
abbrev LineH := Lp ℂ 2 (volume : Measure ℝ)
abbrev SplitH := Lp ℂ 2 ((volume : Measure Plane₂).prod (volume : Measure ℝ))

theorem split_preserving :
    MeasurePreserving (WithLp.ofLp : R3 → Plane₂ × ℝ)
      volume ((volume : Measure Plane₂).prod (volume : Measure ℝ)) := by
  rw [← Measure.volume_eq_prod]
  exact WithLp.volume_preserving_ofLp Plane₂ ℝ

theorem join_preserving :
    MeasurePreserving (WithLp.toLp 2 : Plane₂ × ℝ → R3)
      ((volume : Measure Plane₂).prod (volume : Measure ℝ)) volume := by
  rw [← Measure.volume_eq_prod]
  exact WithLp.volume_preserving_toLp Plane₂ ℝ

def joinL2 : SplitH ≃ₗᵢ[ℂ] H where
  toLinearMap := Lp.compMeasurePreservingₗ ℂ _ split_preserving
  invFun := Lp.compMeasurePreserving _ join_preserving
  left_inv f := by
    exact (Lp.compMeasurePreserving_comp_apply f split_preserving join_preserving).symm.trans
      (Lp.compMeasurePreserving_id_apply f)
  right_inv f := by
    exact (Lp.compMeasurePreserving_comp_apply f join_preserving split_preserving).symm.trans
      (Lp.compMeasurePreserving_id_apply f)
  norm_map' f := Lp.norm_compMeasurePreserving f split_preserving

theorem joinL2_ae (f : SplitH) :
    ∀ᵐ x ∂(volume : Measure R3), joinL2 f x = f x.ofLp :=
  Lp.coeFn_compMeasurePreserving f split_preserving

theorem splitL2_ae (f : H) :
    ∀ᵐ x ∂((volume : Measure Plane₂).prod (volume : Measure ℝ)),
      joinL2.symm f x = f (WithLp.toLp 2 x) :=
  Lp.coeFn_compMeasurePreserving f join_preserving

end Strichartz.Free
