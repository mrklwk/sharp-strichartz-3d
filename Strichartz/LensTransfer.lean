module

public import Strichartz.LensFinite
import all Strichartz.LensFinite

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open MeasureTheory Real

namespace Strichartz.Lens

theorem inverse_congr {u v : ℝ × Space → ℂ} (hu : Measurable u) (hv : Measurable v)
    (he : u =ᵐ[volume] v) : inverse u =ᵐ[normalized] inverse v := by
  let f := fun z => u z - v z
  have hm : Measurable f := hu.sub hv
  have hz : (fun z => density (f z)) =ᵐ[volume] (fun _ => (0:ℝ)) := by
    filter_upwards [he] with z h
    simp [f,h,density,Real.zero_rpow (by norm_num : (10/3:ℝ) ≠ 0)]
  have hi : Integrable (fun z => density (f z)) := (integrable_zero _ _ _).congr hz.symm
  have hh := inverse_finite hm hi
  have h₀ := ((identity_inverse f).transfer (reflect_inverse f) hi.aestronglyMeasurable hh).2
  have ha : mass volume f = 0 := by
    change (∫ z, density (f z)) = 0
    rw [integral_congr_ae hz,integral_zero]
  rw [ha] at h₀
  have hm₀ := (mul_eq_zero.mp h₀.symm).resolve_left constant_pos.ne'
  have h₁ := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ (fun z => density (inverse f z)) by intro z; unfold density; positivity) hh).mp hm₀
  filter_upwards [h₁] with z hz'
  have h₂ : inverse f z = 0 :=
    norm_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).mp hz').1
  have hd : inverse f z = inverse u z - inverse v z := by
    simp only [inverse,first,f]
    split <;> ring
  exact sub_eq_zero.mp (hd.symm.trans h₂)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H → ℝ × Space → ℂ} {K : ℝ}

theorem evolution_inverse (L : Evolution volume U) (hm : ∀ f, Measurable (U f)) :
    Evolution normalized (compactify U) := by
  refine ⟨?_,fun g => inverse_finite (hm g) (L.finite g)⟩
  intro a b f g
  have hi : Measurable (fun z => a • U f z + b • U g z) :=
    ((hm f).const_smul a).add ((hm g).const_smul b)
  exact (inverse_congr (hm _) hi (L.linear a b f g)).trans
    (Filter.Eventually.of_forall fun z => inverse_linear _ _ _ _ z)

theorem maximum_inverse (L : Evolution volume U) (hm : ∀ f, Measurable (U f)) {F : H}
    (M : Maximum volume U K F) : Maximum normalized (compactify U) (K/constant) F := by
  have h := relates_compactify (U := U) (fun f => (L.finite f).aestronglyMeasurable)
  have L' := evolution_inverse L hm
  refine ⟨M.unit,?_,?_⟩
  · rw [eq_div_iff constant_pos.ne',mul_comm,← (h.mass L' F).2,M.value]
  intro g
  have hb := M.bound g
  rw [(h.mass L' g).2] at hb
  rw [div_mul_eq_mul_div,le_div_iff₀ constant_pos,mul_comm]
  exact hb

end Strichartz.Lens
