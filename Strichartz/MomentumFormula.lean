module

public import Strichartz.MomentumTensor
import all Strichartz.MomentumTensor
public import Strichartz.MomentumPlancherel
import all Strichartz.MomentumPlancherel
public import Strichartz.PolarMomentum
import all Strichartz.PolarMomentum
public import Strichartz.UniqueFamily
import all Strichartz.UniqueFamily

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The polarized moment identities in frequency variables -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Collision
open ProductL2

theorem pair_moment {p q r s : Lp ℂ 2 (volume : Measure Plane₂)}
    (hp : Integrable (⇑p)) (hq : Integrable (⇑q))
    (hr : Integrable (⇑r)) (hs : Integrable (⇑s)) :
    Integrable (fun y => star (wave momentum p y * wave momentum q y) *
      (wave momentum r y * wave momentum s y)) ∧
    (∫ y, star (wave momentum p y * wave momentum q y) *
      (wave momentum r y * wave momentum s y)) =
      (↑(1/4:ℝ):ℂ) * ⟪proj (gaussianPair Plane₂) (tensor p q),
        proj (gaussianPair Plane₂) (tensor r s)⟫_ℂ := by
  have h := projected_moment (by norm_num : (0:ℝ) < 1/4)
    (Polar.measurable_domain (E := Plane₂) √2)
    (show MeasurePreserving pairMomentum ((volume : Measure Plane₂).prod volume)
      (shell volume (Polar.domain Plane₂ √2) (1/4)) from Polar.pair_preserving)
    (gaussianPair_family Plane₂)
    (integrable_tensor hp hq) (integrable_tensor hr hs)
  simpa only [wave_pair] using h

theorem triple_moment {p q r s t u : Lp ℂ 2 (volume : Measure ℝ)}
    (hp : Integrable (⇑p)) (hq : Integrable (⇑q)) (hr : Integrable (⇑r))
    (hs : Integrable (⇑s)) (ht : Integrable (⇑t)) (hu : Integrable (⇑u)) :
    Integrable (fun y => star (wave momentum p y * (wave momentum q y * wave momentum r y)) *
      (wave momentum s y * (wave momentum t y * wave momentum u y))) ∧
    (∫ y, star (wave momentum p y * (wave momentum q y * wave momentum r y)) *
      (wave momentum s y * (wave momentum t y * wave momentum u y))) =
      (↑(1/(2*√3):ℝ):ℂ) * ⟪proj (gaussianTriple ℝ) (tensor p (tensor q r)),
        proj (gaussianTriple ℝ) (tensor s (tensor t u))⟫_ℂ := by
  have h := projected_moment (by positivity : (0:ℝ) < 1/(2*√3))
    (Polar.measurable_domain (E := ℝ) √3)
    (show MeasurePreserving tripleMomentum ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
      (shell volume (Polar.domain ℝ √3) (1/(2*√3))) from Polar.triple_preserving)
    (gaussianTriple_family ℝ)
    (integrable_tensor hp (integrable_tensor hq hr)) (integrable_tensor hs (integrable_tensor ht hu))
  simpa only [wave_triple] using h

end Strichartz.Free.Collision
