module

public import Strichartz.TTOutput
import all Strichartz.TTOutput

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Real linearity and the L² norm in product coordinates -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Lens

theorem linear_U (a b : ℝ) (f g : H) :
    U (a • f+b • g) =ᵐ[volume] fun z => a • U f z + b • U g z := by
  have hm : Measurable (fun z => a • U f z + b • U g z) :=
    ((measurable_U f).const_smul a).add ((measurable_U g).const_smul b)
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_U _) hm)).2
  apply Filter.Eventually.of_forall
  intro t
  have he : ∀ᵐ x ∂volume, flow t (a • f+b • g) x = a • flow t f x + b • flow t g x := by
    rw [flow_real]
    filter_upwards [Lp.coeFn_add (a • flow t f) (b • flow t g),Lp.coeFn_smul a (flow t f),
      Lp.coeFn_smul b (flow t g)] with x h₁ h₂ h₃
    simp only [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply]
  filter_upwards [U_slice t (a • f+b • g),U_slice t f,U_slice t g,
    coord_volume.quasiMeasurePreserving.ae he] with x hf hg hh h
  exact hf.trans (h.trans (by rw [hg,hh]))

theorem norm_square (f : H) : ‖f‖^2 = ∫ x : Lens.Space, ‖f (coord x)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  have hi := L2.integrable_inner (𝕜 := ℝ) f f
  simp only [real_inner_self_eq_norm_sq] at hi
  have map_int (φ : R3 → ℝ) (hm : Integrable φ) :
      (∫ x, φ x) = ∫ y, φ (coord y) := by
    rw [← coord_volume.map_eq]
    exact integral_map coord_volume.aemeasurable (by
      rw [coord_volume.map_eq]
      exact hm.aestronglyMeasurable)
  exact map_int _ hi

end Strichartz.Free
