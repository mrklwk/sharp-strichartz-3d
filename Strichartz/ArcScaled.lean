module

public import Strichartz.ArcJoint
import all Strichartz.ArcJoint

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A positive parameter balances the two marginals of the
reweighted Schmidt series in the quadratic estimate. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens Variational SmoothMax

theorem free_young_scaled (x v : ℂ) {p : ℝ} (hp : 0 < p) :
    ‖x*v‖^(4/3:ℝ) ≤ value J * (112867/300000) *
        (2*(p*(4*‖x‖^2)) + p⁻¹^2*((2*√3)*‖v‖^4)) := by
  have hk := law.value_pos
  rw [mul_assoc,← div_le_iff₀' hk]
  apply Schmidt.quad_weight (by positivity) (by positivity)
  have he : (p*(4*‖x‖^2))^2*(p⁻¹^2*((2*√3)*‖v‖^4)) =
      (4*‖x‖^2)^2*((2*√3)*‖v‖^4) := by field_simp
  rw [mul_assoc ((112867/100000:ℝ)^3),he,div_pow,← Real.rpow_mul_natCast (norm_nonneg _),
    show (4/3:ℝ)*↑(3:ℕ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast,
    norm_mul,mul_pow,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right gaussian_coefficient
    (by positivity : 0 ≤ ‖x‖^4*‖v‖^4)]

namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem product_young_scaled {p : ℝ} (hp : 0 < p) :
    ∀ᵐ z ∂volume, ‖U d.G z‖^(4/3:ℝ) ≤ value J * (112867/300000) *
        (2*(p*d.planeDensity (z.1,z.2.1)) + p⁻¹^2*d.lineDensity (z.1,z.2.2)) := by
  filter_upwards [free_rank (d.g o₁) (d.v o₁)] with z hz
  rw [G,hz]
  exact free_young_scaled _ _ hp

variable [Countable ι] [Nonempty ι]

theorem quadratic_scaled (k : ℝ) {p : ℝ} (hp : 0 < p) :
    Schmidt.Joint.quad k volume (U d.G) (U d.R) d.t ≤ value J * (112867/300000) *
      (2*p*(k^2*d.headPlane+d.t^2*d.mixedPlane)+p⁻¹^2*(k^2*(1-d.gap₆)+d.t^2/3)) := by
  let W := k • d.G + d.t • d.R
  obtain ⟨r,hr,hw,h₁,h₂⟩ := d.gap_series k
  obtain ⟨ix,hx⟩ := d.plane_weighted hr hw h₁
  obtain ⟨iy,hy⟩ := d.corrected_line hr hw h₂
  have h := quadratic_from_moments (G := d.G) (W := W)
    (X := fun z => p*d.planeDensity (z.1,z.2.1))
    (Y := fun z => p⁻¹^2*d.lineDensity (z.1,z.2.2))
    (a := p*(k^2*d.headPlane+d.t^2*d.mixedPlane))
    (b := p⁻¹^2*(k^2*(1-d.gap₆)+d.t^2/3))
    (d.product_young_scaled hp)
    (by simpa only [mul_assoc] using ix.const_mul p)
    (by simpa only [mul_assoc] using iy.const_mul (p⁻¹^2))
    (by simp only [mul_assoc,integral_const_mul]; exact mul_le_mul_of_nonneg_left hx hp.le)
    (by simp only [mul_assoc,integral_const_mul]; exact mul_le_mul_of_nonneg_left hy (sq_nonneg _))
  rw [mul_assoc 2 p]
  unfold Schmidt.Joint.quad
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [linear_U k d.t d.G d.R] with z hz
  dsimp only [W]
  rw [hz]

end Decomposition
end Strichartz.Free
