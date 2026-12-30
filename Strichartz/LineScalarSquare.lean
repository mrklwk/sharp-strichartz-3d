module

public import Strichartz.ArcJointMoments
import all Strichartz.ArcJointMoments
public import Strichartz.LineScalarMixed
import all Strichartz.LineScalarMixed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Consequences for the mixed moment of the actual line factor. -/
noncomputable section
namespace Strichartz.Free.Decomposition
open Lens Variational SmoothMax Extract LineScalar Gauss
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem line_interpolation :
    1-d.gap₁₀ ≤ 269/250*(1-Stability.D (lineSquare (d.v o₁))) := by
  have h : 0 ≤ 1-d.gap₁₀ :=
    nonneg_of_mul_nonneg_left ((Variational.nonneg _).trans_eq d.cube_gap) law.value_pos
  linarith only [d.square_gap,h,mul_le_mul_of_nonneg_right sharper_K h]

theorem line_mixed_large {u : ℝ} (hl : 39/250 ≤ u) (hu : u ≤ 1)
    (ht : ¬Stability.Exception) (hs : Stability.below (lineSquare (d.v o₁)) ((1-u)^2)) :
    1/20 ≤ d.gap₁₀ := by
  apply from_planar hl hu _ d.line_interpolation
  intro hd
  have hg : ‖lineSquare (d.v o₁)‖ = 1 := by
    rw [lineSquare_norm,d.line.norm_eq_one,one_mul]
  obtain ⟨a,G,hG,hm,hq,hl'⟩ := Stability.six_overlap hg hd
  by_contra! h
  exact ht ⟨_,a,G,hg,hG,hm,hd,hq,hl',by linarith only [hs hG,h]⟩

theorem line_mixed_small {u : ℝ} (hu : 0 ≤ u) (ht : u ≤ 39/250)
    (hf : (1-u)^2 ≤ 3/4 → 3/2*(1-u)^3*u ≤ Stability.D (lineSquare (d.v o₁)))
    (hv : 3/4 < (1-u)^2 → (1-d.gap₁₀)^2 ≤ barrier (u*(2-u))^3) :
    target u ≤ d.gap₁₀ := by
  rcases le_or_gt ((1-u)^2) (3/4) with h|h
  · have hl : 2/15 ≤ u := by
      by_contra! hx
      nlinarith only [h,hx]
    exact from_four hl ht (hf h) d.line_interpolation
  have hm : u ≤ 27/200 := by
    by_contra! hx
    nlinarith only [h,hx,ht]
  exact from_barrier hu hm (hv h)

end Strichartz.Free.Decomposition
