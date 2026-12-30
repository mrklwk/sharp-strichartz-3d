module

public import Strichartz.SmoothAngleCoords
import all Strichartz.SmoothAngleCoords
public import Strichartz.FreeMass
import all Strichartz.FreeMass

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Equality for trajectories with the Gaussian modulus -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens

def Profile (G : H) : Prop :=
  ∀ t : ℝ, ∀ᵐ x : R3 ∂volume, ‖flow t G x‖ =
    π ^ (-3/4:ℝ) * (1+4*t^2)^(-3/4:ℝ) * exp (-‖x‖^2/(2*(1+4*t^2)))

variable {G : H}

theorem Profile.formula (h : Profile G) (t : ℝ) :
    ∀ᵐ x : Lens.Space ∂volume, ‖U G (t,x)‖ =
      π ^ (-3/4:ℝ) * (1+4*t^2)^(-3/4:ℝ) * exp (-radiusSq x/(2*(1+4*t^2))) := by
  filter_upwards [U_slice t G,coord_volume.quasiMeasurePreserving.ae (h t)] with x hu he
  rw [hu,he,coord_sq]

theorem Profile.unit (h : Profile G) : ‖G‖ = 1 := by
  have he : ‖G‖^2 = 1 := by
    rw [norm_square,← ground_unit]
    apply integral_congr_ae
    filter_upwards [coord_volume.quasiMeasurePreserving.ae (h 0)] with x hx
    rw [flow_zero,coord_sq] at hx
    rw [hx,ground_norm]
    norm_num
  nlinarith [norm_nonneg G]

theorem orbit_self (f : H) : Orbit (U f) (U f) := by
  refine ⟨1, 0, fun _ => 0, one_pos, ?_⟩
  simp

theorem Profile.orbit (h : Profile G) {f : H} (ho : Orbit (U f) (U G)) :
    mass volume (U f) = constant := ho.mass_free_gaussian (measurable_U f) h.formula

theorem Profile.mass_eq (h : Profile G) : mass volume (U G) = constant :=
  h.orbit (orbit_self G)

theorem Profile.integrable (h : Profile G) :
    Integrable (fun z => density (U G z)) := by
  by_contra hn
  have he : mass volume (U G) = 0 := integral_undef hn
  exact constant_pos.ne' (h.mass_eq.symm.trans he)

end Strichartz.Free
