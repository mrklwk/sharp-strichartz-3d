module

public import Strichartz.RadialWitnessDisk
import all Strichartz.RadialWitnessDisk
public import Strichartz.ArcSmall
import all Strichartz.ArcSmall

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The first physical planar radial coefficient vanishes

At an actual closest Gaussian, variation through the physical Gaussian
disk annihilates the first radial mode. We also retain weak holomorphy,
the zeroth coefficient and the exact global disk overlap bound. -/
noncomputable section
open MeasureTheory Real Metric
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Decomposition
open Gauss Stability Stability.SixProbe Stability.SixProbe.RadialWitness
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : PlaneH} {y : Plane₂}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

/-- Width variation at a closest Gaussian removes the physical radial tangent. -/
theorem best_plane_radial_zero (hp : d.BestPlane a p) (hy : centered p a.re y) :
    ⟪d.g o₁,radial p a.re y⟫_ℂ = 0 := by
  have he := tangent_bound hp.1 hy hp.2
  change energy (d.g o₁) p a.re y ≤
    4*(‖⟪d.g o₁,p⟫_ℂ‖^2-‖⟪d.g o₁,p⟫_ℂ‖^2) at he
  unfold energy at he
  have hz : ‖⟪d.g o₁,radial p a.re y⟫_ℂ‖^2 = 0 := by
    nlinarith only [he,sq_nonneg ‖⟪d.g o₁,SixProbe.first p a.re y⟫_ℂ‖,
      sq_nonneg ‖⟪d.g o₁,SixProbe.second p a.re y⟫_ℂ‖,
      sq_nonneg ‖⟪d.g o₁,radial p a.re y⟫_ℂ‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- The scalar generating function is weakly holomorphic on the whole disk. -/
theorem radial_overlap_holomorphic (hp : d.BestPlane a p) (hy : centered p a.re y) :
    DifferentiableOn ℂ (fun z => ⟪d.g o₁,disk p a.re y z⟫_ℂ) (ball 0 1) :=
  direction.holomorphic (d.g o₁) hy hp.1.2.1

theorem radial_overlap_zero (p : PlaneH) (r : ℝ) (y : Plane₂) :
    ‖⟪d.g o₁,disk p r y 0⟫_ℂ‖ = d.planeHit p := by
  rw [disk_zero]
  rfl

/-- This is the actual first Taylor coefficient, not an assumed zero mode. -/
theorem radial_overlap_derivative_zero (hp : d.BestPlane a p) (hy : centered p a.re y) :
    deriv (fun z => ⟪d.g o₁,disk p a.re y z⟫_ℂ) 0 = 0 := by
  have hd := direction.derivative (d.g o₁) hy hp.1.2.1
  simpa [disk,direction,d.best_plane_radial_zero hp hy] using hd

/-- The closest-Gaussian condition controls the genuine disk overlap. -/
theorem radial_overlap_bound (hp : d.BestPlane a p) (hy : centered p a.re y)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖⟪d.g o₁,disk p a.re y z⟫_ℂ‖^2 ≤
      d.planeHit p^2 / (1-‖z‖^2) := by
  have hb := hp.2 (normalized_width hp.1 hy hz)
  unfold overlap normalized at hb
  rw [inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),mul_pow,inv_pow] at hb
  have hn := disk_norm_sq hy hp.1.2.1 hz
  rw [hn,inv_inv] at hb
  have hd : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  exact (le_div_iff₀ hd).mpr (by nlinarith only [hb])

/-- The center needed above exists for every actual closest Gaussian. -/
theorem best_plane_radial_data (hp : d.BestPlane a p) :
    ∃ y : Plane₂, centered p a.re y ∧
      ⟪d.g o₁,radial p a.re y⟫_ℂ = 0 ∧
      DifferentiableOn ℂ (fun z => ⟪d.g o₁,disk p a.re y z⟫_ℂ) (ball 0 1) ∧
      deriv (fun z => ⟪d.g o₁,disk p a.re y z⟫_ℂ) 0 = 0 ∧
      ∀ z : ℂ, ‖z‖ < 1 → ‖⟪d.g o₁,disk p a.re y z⟫_ℂ‖^2 ≤
        d.planeHit p^2/(1-‖z‖^2) := by
  obtain ⟨y,hy⟩ := exists_center hp.1
  exact ⟨y,hy,d.best_plane_radial_zero hp hy,d.radial_overlap_holomorphic hp hy,
    d.radial_overlap_derivative_zero hp hy,fun _ hz => d.radial_overlap_bound hp hy hz⟩

end Strichartz.Free.Decomposition
