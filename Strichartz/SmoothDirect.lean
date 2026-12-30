module

public import Strichartz.SmoothQuadratic
import all Strichartz.SmoothQuadratic
public import Strichartz.Tangent
import all Strichartz.Tangent

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A direct estimate for the signed square

The same marginal estimate works with any coefficient of the leading
product. Applying it to the whole signed square avoids the centered
integral and the tenth line moment in this step.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
open Lens Variational SmoothMax
variable {F : H} {ι : Type} [Countable ι] (d : Decomposition F ι) {n : ℕ}

theorem direct_square [Nonempty ι] (a : ℝ) :
    square volume (U F) (U d.G) d.first⁻¹ a ≤
      value J * (112867/300000) * (2*((1-a*Schmidt.w d.t)^2*d.headPlane +
        d.t^2*d.mixedPlane)+(1-a*Schmidt.w d.t)^2+d.t^2/3) := by
  let k := 1-a*Schmidt.w d.t
  let W := k • d.G + d.t • d.R
  obtain ⟨r,hr,hw,hp,hl⟩ := d.weighted_series k
  obtain ⟨ix,hx⟩ := d.plane_weighted hr hw hp
  obtain ⟨iy,hy⟩ := d.line_weighted hr hw hl
  have h := quadratic_from_moments (G := d.G) (W := W)
    (X := fun z => d.planeDensity (z.1,z.2.1)) (Y := fun z => d.lineDensity (z.1,z.2.2))
    d.product_young ix iy hx hy
  unfold square
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.trans (le_of_eq ?_))
  · filter_upwards [linear_U k d.t d.G d.R,d.scaled_evolution] with z hz he
    dsimp only [W]
    rw [hz,he,d.first_scale]
    have eq : U d.G z + d.t • U d.R z - (a*Schmidt.w d.t) • U d.G z =
        k • U d.G z + d.t • U d.R z := by
      unfold k
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [eq]
  · unfold k
    ring

theorem center_only (h : LateMaximum n F) (he : d.centerEstimate) :
    19/25 < d.first^2 ∧ d.t < 281/500 := by
  rcases d.leading_dichotomy h with h₁|⟨ht₀,_,hc|hq⟩
  · exact h₁
  · exact (hc he).elim
  haveI : Nonempty ι := by
    by_contra! hi
    have hh := d.tail_mass.unique hasSum_empty
    -- In rank one the tail is zero.
    have ht₁ : d.t = 0 := by simp [t,tail,hh]
    linarith only [ht₀,ht₁]
  exact (hq d.quadratic_bound).elim

private theorem eighth_support :
    SupportingLine (1/8) (141/5000) ((1-1/8)^2+141/5000)
      ((4-14*(1/8)+10*((1/8)^2+141/5000))/3) :=
  Tables.support (r := 217/200) (by norm_num) (by norm_num) (by norm_num [Tables.check])

theorem direct_inequality [Nonempty ι] (h : LateMaximum n F) {y : ℝ}
    (hy : 0 < y) (he : y^3 = Schmidt.w d.t) :
    (999999/1000000)*y*((1-1/8)^2+141/5000) <
      (112867/300000)*(2*((1-1/8*Schmidt.w d.t)^2*d.headPlane +
        d.t^2*d.mixedPlane)+(1-1/8*Schmidt.w d.t)^2+d.t^2/3) +
        (141/5000)*(Schmidt.w d.t)^2 := by
  have hp := d.first_pos
  have hb : d.first⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [hp,(d.late_concentration h).1]
  have hi : ⟪F,d.G⟫_ℝ = d.first := d.direction_pair (.inl ())
  have hs := signed_margin d.unit h.2.2.2.2 d.G_unit eighth_support (by norm_num)
    (by norm_num) (inv_nonneg.mpr hp.le) hb hy (he.trans d.first_scale.symm)
    (by rw [hi,inv_mul_cancel₀ hp.ne'])
  rw [d.first_scale] at hs
  have hx := d.direct_square (1/8)
  have hu := mul_le_mul_of_nonneg_left (law.le_value d.G_unit)
    (by positivity : 0 ≤ (141/5000:ℝ)*(Schmidt.w d.t)^2)
  apply lt_of_mul_lt_mul_left _ law.value_pos.le
  linarith only [hs,hx,hu]

end Strichartz.Free.Decomposition
