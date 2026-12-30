module

public import Strichartz.ProjectionDeficit
import all Strichartz.ProjectionDeficit
public import Strichartz.PlanarMomentPairing
import all Strichartz.PlanarMomentPairing
public import Strichartz.StabilityPair
import all Strichartz.StabilityPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The planar cross-term estimate in the Gaussian replacement argument,
including the actual oscillator integral and its integrability. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens ProductL2
set_option maxHeartbeats 1000000

def planarWeightedPair (g p q : PlaneH) (z : ℝ × Plane) : ℂ :=
  (Strichartz.Space.plane (planeOsc g z.1) z.2:ℂ)*
    conj (planeOsc p z.1 z.2)*planeOsc q z.1 z.2

theorem planarWeightedPair_eq (g p q : PlaneH) (z : ℝ × Plane) :
    conj (pairOsc g p z)*pairOsc g q z=planarWeightedPair g p q z := by
  have hs : ((√(2*π):ℝ):ℂ)^2=2*(π:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 2*π by positivity)
  unfold planarWeightedPair pairOsc Strichartz.Space.plane
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  calc
    _ = ((√(2*π):ℝ):ℂ)^2 * (conj (planeOsc g z.1 z.2)*planeOsc g z.1 z.2)*
        conj (planeOsc p z.1 z.2)*planeOsc q z.1 z.2 := by ring
    _ = _ := by rw [hs]; norm_num only [Complex.ofReal_ofNat]

theorem planar_weighted_pairing (g p q : PlaneH) :
    Integrable (planarWeightedPair g p q) (angle.prod volume) ∧
      (∫ z, planarWeightedPair g p q z ∂angle.prod volume)=
        ⟪pairProj (Collision.generators Plane₂) g p,
          pairProj (Collision.generators Plane₂) g q⟫_ℂ := by
  simpa only [planarWeightedPair_eq] using planar_pairing plane_projection g p q

theorem planar_orthogonal_half {g p : PlaneH} (hg : ‖g‖=1) (hp : ⟪g,p⟫_ℂ=0) :
    (∫ z, fourthField g p z ∂angle.prod volume) ≤ ‖p‖^2/2 := by
  rw [(plane_projection g p).2]
  exact pair_projected_half _ hg hp

theorem planar_cross_deficit {g p : PlaneH} (hg : ‖g‖=1) (hp : ⟪g,p⟫_ℂ=0) :
    ‖∫ z, planarWeightedPair g g p z ∂angle.prod volume‖^2 ≤
      Stability.D g*(‖p‖^2/2-∫ z, fourthField g p z ∂angle.prod volume) := by
  rw [(planar_weighted_pairing g g p).2,Stability.deficit hg,(plane_projection g p).2]
  exact pair_projected_cross _ hg hp

end Strichartz.Free
