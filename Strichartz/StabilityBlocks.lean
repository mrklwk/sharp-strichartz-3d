module

public import Strichartz.StabilityData
import all Strichartz.StabilityData

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Passing from the diagonal weights of (30) to the two-copy estimate (29).
All sums are infinite. The lower bound for the tilted square is the part
requiring the Hermite basis and the certified matrix inequality. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Stability
open ProductL2 Gauss

abbrev Idx := {i : ℕ × ℕ // 2 ≤ max i.1 i.2}

def intercept (l r : ℝ) := 29/200 * (1+r) * (1+r+2*l*r)
def weight (l r v : ℝ) := r*v - intercept l r
def envelope (l lo hi v : ℝ) := min (weight l lo v) (weight l hi v)

theorem concave {l lo hi r : ℝ} (hl : 0 ≤ l) (hlo : lo ≤ r) (hhi : r ≤ hi) (v : ℝ) :
    envelope l lo hi v ≤ weight l r v := by
  rcases hlo.eq_or_lt with he|he
  · subst r
    exact min_le_left _ _
  have h1 : envelope l lo hi v ≤ weight l lo v := min_le_left _ _
  have h2 : envelope l lo hi v ≤ weight l hi v := min_le_right _ _
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (he.trans_le hhi))
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi))
    (show 0 ≤ (hi-lo)*(1+2*l) from mul_nonneg (sub_nonneg.mpr (hlo.trans hhi)) (by positivity))
  have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hhi)
  have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hlo)
  unfold weight intercept at h4 h5 ⊢
  linarith only [h3,h4,h5]

def tilted (g G : PlaneH) (l : ℝ) :=
  Q (tensor g g) + ((l/2:ℝ):ℂ) • mix g G

theorem tilted_norm (g G : PlaneH) {l : ℝ} (hl : 0 ≤ l) :
    ‖tilted g G l‖^2 = D g + l*moment g G + (l/2)^2 * ‖mix g G‖^2 := by
  rw [tilted,norm_add_sq (𝕜 := ℂ),inner_smul_right,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ l/2)]
  change ‖Q (tensor g g)‖^2 + 2*((↑(l/2:ℝ):ℂ)*⟪Q (tensor g g),mix g G⟫_ℂ).re +
    (l/2*‖mix g G‖)^2 = _
  rw [Complex.re_ofReal_mul,D,moment]
  ring

structure BlockData (g G : PlaneH) (l lo hi : ℝ) where
  y : Idx → ℝ
  x : Idx → ℝ
  p : Idx → ℝ
  z : Idx → ℝ
  W : ℝ
  Z : ℝ
  V : ℝ
  pos : 0 ≤ y
  weights : 0 ≤ x
  mass : HasSum y (1-overlap g G)
  weighted : HasSum (fun i => x i*y i) W
  endpoint : ∀ i, (1+l/2)^2*z i = x i + (l/2)^2*(1-p i)
  endpoint_sum : HasSum (fun i => z i*y i) Z
  endpoint_geom : HasSum (fun i => 2*overlap g G*(1-p i)*y i) (‖mix g G‖^2)
  interior : HasSum (fun ij : Idx × Idx =>
    envelope l lo hi (x ij.1+x ij.2)*y ij.1*y ij.2) V
  matrix : 2*overlap g G*(1+l/2)^2*Z - V ≤ ‖tilted g G l‖^2

namespace BlockData
variable {g G : PlaneH} {l lo hi : ℝ} (h : BlockData g G l lo hi)

theorem ends : 2*overlap g G*(1+l/2)^2*h.Z =
    2*overlap g G*h.W + (l/2)^2*‖mix g G‖^2 := by
  have h1 := h.endpoint_sum.mul_left (2*overlap g G*(1+l/2)^2)
  have h2 := (h.weighted.mul_left (2*overlap g G)).add (h.endpoint_geom.mul_left ((l/2)^2))
  apply h1.unique
  refine h2.congr_fun ?_
  intro i
  linarith only [congrArg (fun z => 2*overlap g G*z*h.y i) (h.endpoint i)]

theorem inside {r : ℝ} (hl : 0 ≤ l) (hlo : lo ≤ r) (hhi : r ≤ hi) :
    h.V ≤ 2*r*h.W*(1-overlap g G) - intercept l r*(1-overlap g G)^2 := by
  have hp : 0 ≤ fun i => h.x i*h.y i := fun i => mul_nonneg (h.weights i) (h.pos i)
  have hm := h.mass
  have hw := h.weighted
  have h1 := hw.mul hm (hw.summable.mul_of_nonneg hm.summable hp h.pos)
  have h2 := hm.mul hw (hm.summable.mul_of_nonneg hw.summable h.pos hp)
  have h3 := hm.mul hm (hm.summable.mul_of_nonneg hm.summable h.pos h.pos)
  have hs := ((h1.add h2).mul_left r).sub (h3.mul_left (intercept l r))
  refine le_trans (hasSum_le ?_ h.interior hs) (le_of_eq (by ring))
  intro ij
  have hb := mul_le_mul_of_nonneg_right (concave hl hlo hhi (h.x ij.1+h.x ij.2))
    (mul_nonneg (h.pos ij.1) (h.pos ij.2))
  unfold weight at hb
  linarith only [hb]

theorem inequality {r : ℝ} (hl : 0 ≤ l) (hlo : lo ≤ r) (hhi : r ≤ hi) :
    2*(overlap g G-r*(1-overlap g G))*h.W + intercept l r*(1-overlap g G)^2 ≤
      D g + l*moment g G := by
  have he := h.matrix
  rw [tilted_norm g G hl,h.ends] at he
  linarith only [he,h.inside hl hlo hhi]

end BlockData
end Strichartz.Free.Stability
