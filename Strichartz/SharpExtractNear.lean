module

public import Strichartz.SharpExtract
import all Strichartz.SharpExtract
public import Strichartz.SharpExtractMove
import all Strichartz.SharpExtractMove

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The near-plane and near-line case

The test of the planar factor with the original leading line vector gives
the lower constraint on the Schmidt ratio. For a line vector nearly aligned
with a test of the planar width, a common Gaussian already suffices.
-/
noncomputable section
open Real
open scoped InnerProductSpace
namespace Strichartz.Free

namespace Gauss
/-- The second Gaussian test permits an arbitrary line factor. -/
def PlaneLarge (F : H) : Prop :=
  ∃ (a : ℂ) (p : PlaneH) (v : LineH), Width a p ∧ ‖v‖ = 1 ∧
    639/1000 < ‖⟪F,separatedInput p v⟫_ℂ‖^2
end Gauss

namespace Decomposition
open Gauss
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : PlaneH} {q u : LineH}
  {n : ℕ}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem plane_constraint (h : ¬ PlaneLarge F) (hp : Width a p) :
    d.planeHit p^2 ≤ 639/1000*(1+d.t^2) := by
  have hv := d.line.norm_eq_one o₁
  have he : d.lineHit (d.v o₁) = 1 := by
    rw [lineHit,inner_self_eq_norm_sq_to_K,hv]
    norm_num
  have hb : ‖⟪F,separatedInput p (d.v o₁)⟫_ℂ‖^2 ≤ 639/1000 :=
    le_of_not_gt fun hh => h ⟨a,p,_,hp,hv,hh⟩
  have hs := d.product_bound hp.1 hv
  rw [he,one_pow,sub_self,mul_zero,Real.sqrt_zero,mul_zero,add_zero,mul_one] at hs
  have h₀ : 0 ≤ d.first * d.planeHit p := mul_nonneg d.first_pos.le (norm_nonneg _)
  have hu := (pow_le_pow_left₀ h₀ hs 2).trans hb
  rw [mul_pow] at hu
  apply le_of_mul_le_mul_left _ (pow_pos d.first_pos 2)
  rw [mul_left_comm (d.first^2) (639/1000),d.scale_id,mul_one]
  exact hu

theorem near_plane_radius (h : ¬ PlaneLarge F) (hp : Width a p)
    (hd : 1-d.headPlane < 29/200)
    (hs : 29/66*(1-d.planeHit p^2) ≤ 1-d.headPlane) :
    109/500 < d.t ∧
    1-639/1000*(1+d.t^2) ≤ 1-d.planeHit p^2 ∧
    1-d.planeHit p^2 ≤ (1-d.headPlane)/(439/1000) := by
  have hc := d.plane_constraint h hp
  have hu : d.planeHit p ≤ 1 := by
    unfold planeHit
    simpa only [d.plane.norm_eq_one,hp.1,one_mul] using
      (norm_inner_le_norm (𝕜 := ℂ) (d.g o₁) p)
  have ht : 0 ≤ d.t := div_nonneg (Real.sqrt_nonneg _) d.first_pos.le
  refine ⟨?_,by linarith only [hc],?_⟩
  · by_contra! hle
    linarith only [hc,hd,hs,pow_le_pow_left₀ ht hle 2]
  · rw [le_div_iff₀ (by norm_num)]
    have hw : 0 ≤ d.planeHit p := norm_nonneg _
    linarith only [hs,pow_le_pow_left₀ hw hu 2]

theorem extract_near [Countable ι] (hm : LateMaximum n F) (hp : Width a p)
    (hq : Width a q) (hu : ‖u‖ = 1) (hx : 67/100 ≤ d.planeHit p^2)
    (hy : 844/1000 ≤ d.lineHit u^2) (hz : 98/100 ≤ ‖⟪u,q⟫_ℂ‖^2) :
    Large F := by
  have hp₀ : 0 ≤ d.planeHit p := norm_nonneg _
  have hp₁ : 818/1000 ≤ d.planeHit p :=
    (sq_le_sq₀ (by norm_num) hp₀).mp ((by norm_num : (818/1000:ℝ)^2 ≤ 67/100).trans hx)
  have hq₁ : 85/100 ≤ d.lineHit q := line_moved (d.line.norm_eq_one o₁) hq.1 hu hy hz
  exact d.extract_of_sum hm hp hq (by linarith only [hp₁,hq₁])

theorem near_dichotomy [Countable ι] (hm : LateMaximum n F)
    (hp : Width a p) (hu : ‖u‖ = 1)
    (hd : 1-d.headPlane < 29/200)
    (hs : 29/66*(1-d.planeHit p^2) ≤ 1-d.headPlane)
    (hy : 1-d.lineHit u^2 ≤ 156/1000) :
    Large F ∨ PlaneLarge F ∨
    (109/500 < d.t ∧ d.t < 3/5 ∧
     1-639/1000*(1+d.t^2) ≤ 1-d.planeHit p^2 ∧
     1-d.planeHit p^2 ≤ (1-d.headPlane)/(439/1000) ∧
     ∀ q : LineH, Width a q →
       ‖⟪u,q⟫_ℂ‖^2 < 98/100 ∧ d.planeHit p + d.lineHit q ≤ ArcBounds.sumLimit d.t) := by
  by_cases h : Large F
  · exact Or.inl h
  by_cases h' : PlaneLarge F
  · exact Or.inr (Or.inl h')
  obtain ⟨ht,h₁,h₂⟩ := d.near_plane_radius h' hp hd hs
  have h₃ := (d.direct_weight hm).2
  refine Or.inr (Or.inr ⟨ht,h₃,h₁,h₂,fun q hq => ⟨?_,?_⟩⟩)
  · exact lt_of_not_ge fun hge => h (d.extract_near hm hp hq hu
      (by linarith only [hd,hs]) (by linarith only [hy]) hge)
  · exact d.overlap_sum_constraint h hp hq le_rfl (by linarith only [h₃])

end Decomposition
end Strichartz.Free
