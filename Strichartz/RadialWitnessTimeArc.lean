module

public import Strichartz.RadialWitnessTime
import all Strichartz.RadialWitnessTime

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The exact radial expansion on a physical free-time arc

The image interval uses the actual Gaussian phase of the free flow.
This is a weighted time integral of the physical disk pairing; identifying
the spatial moment density with its Hölder lower bound remains separate. -/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss.OscTime

def physicalArc (r φ : ℝ) := localTime r '' Ioc (-φ/2) (φ/2)

theorem physicalArc_disk (g p : PlaneH) {r φ : ℝ} (y : Plane₂) (R : ℝ)
    (hr : 0<r) (hφ : 0≤φ) (hφ1 : φ<π) :
    (∫ t in physicalArc r φ, (μ (r:ℂ) t:ℂ)*
      ⟪g,disk p r y ((R:ℂ)*ρ (r:ℂ) t)⟫_ℂ) = arcDisk g p r y R φ := by
  have hsub : Ioc (-φ/2) (φ/2)⊆Lens.window := by
    intro θ hθ
    constructor <;> linarith [hθ.1,hθ.2]
  rw [physicalArc,physical_time_arc_integral hr measurableSet_Ioc hsub
    (fun w : ℂ => ⟪g,disk p r y ((R:ℂ)*w)⟫_ℂ)]
  let f : ℝ → ℂ := fun θ => ⟪g,disk p r y ((R:ℂ)*Complex.exp (-Complex.I*(θ:ℂ)))⟫_ℂ
  have he (θ : ℝ) : ⟪g,disk p r y ((R:ℂ)*Complex.exp (-2*Complex.I*(θ:ℂ)))⟫_ℂ = f (2*θ) := by
    dsimp only [f]
    have hx : -2*Complex.I*(θ:ℂ) = -Complex.I*((2*θ:ℝ):ℂ) := by
      push_cast
      ring
    rw [hx]
  simp_rw [he]
  rw [← intervalIntegral.integral_of_le (show -φ/2≤φ/2 by linarith),
    intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ)≠0)]
  have hleft : 2*(-φ/2) = -φ := by ring
  have hright : 2*(φ/2) = φ := by ring
  rw [hleft,hright,arcDisk]
  erw [Complex.real_smul]
  change (1/π:ℂ)*((↑((2:ℝ)⁻¹):ℂ) * (∫ θ in -φ..φ, f θ)) =
    (∫ θ in -φ..φ, f θ)/(2*π:ℂ)
  push_cast
  ring

/-- The genuine physical-time arc has the exact infinite radial coefficients. -/
theorem physicalArc_hasSum (g : PlaneH) {p : PlaneH} {r R φ : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) (hR : 0≤R) (hR1 : R<1)
    (hφ : 0≤φ) (hφ1 : φ<π) :
    HasSum (fun n : ℕ => ⟪g,radialMode p r y n⟫_ℂ*(R:ℂ)^n * ArcBounds.arcCoefficient φ n)
      (∫ t in physicalArc r φ, (μ (r:ℂ) t:ℂ)*
        ⟪g,disk p r y ((R:ℂ)*ρ (r:ℂ) t)⟫_ℂ) := by
  rw [physicalArc_disk g p y R hr hφ hφ1]
  exact arcDisk_hasSum g h hr hR hR1 hφ

end Strichartz.Free.Stability.SixProbe.RadialWitness
