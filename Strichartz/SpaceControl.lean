module

public import Strichartz.SpaceKernel
import all Strichartz.SpaceKernel
public import Strichartz.SpaceDecay
import all Strichartz.SpaceDecay

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Spatial interpolation applied to the free propagator -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.SpaceKernel

theorem space_of_interp
    (h : ∀ {K : R3 × R3 → ℂ} {D : ℝ}, 0 < D → Measurable K → (∀ z, ‖K z‖ ≤ D) →
      (∀ f g : R3 → ℂ, SpaceCut f → SpaceCut g →
        ‖∫ z, K z * f z.1 * g z.2 ∂volume.prod volume‖ ≤
        √(∫ x, ‖f x‖^2) * √(∫ x, ‖g x‖^2)) →
      ∀ {f g : R3 → ℂ}, SpaceCut f → SpaceCut g →
      ‖∫ z, K z * f z.1 * g z.2 ∂volume.prod volume‖ ≤
        D^(2/5:ℝ) * (∫ x, ‖f x‖^(10/7:ℝ))^(7/10:ℝ) * (∫ x, ‖g x‖^(10/7:ℝ))^(7/10:ℝ)) :
    SpaceControl := by
  intro r hr f g u v hu hv hf hg
  have hfs : ⇑f =ᵐ[volume] fun x => star (star (u x)) := by simpa using hf
  rw [← formula hr (star_cut hu) hv hfs hg]
  have hi := h (dpos hr) (meas r) (fun z => heatKernel_le hr le_rfl _) (bound hr) (star_cut hu) hv
  simp only [norm_star] at hi
  apply hi.trans
  rw [mul_assoc, mul_comm (dispersive r ^ (2/5:ℝ))]
  exact mul_le_mul_of_nonneg_left (decay hr)
    (mul_nonneg (Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _)
      (Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _))

end Strichartz.Free.SpaceKernel
