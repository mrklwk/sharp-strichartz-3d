module

public import Strichartz.RadialWitnessModes
import all Strichartz.RadialWitnessModes
public import Strichartz.RadialWitnessTangent
import all Strichartz.RadialWitnessTangent

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The actual planar coefficient tail required by the arc argument

These coefficients are inner products of the leading input with the physical
Laguerre modes. The tail mass is proved by orthonormality and Gaussian
stationarity, rather than supplied as an abstract radial witness. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
open Gauss Stability Stability.SixProbe Stability.SixProbe.RadialWitness
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : PlaneH} {y : Plane₂}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

def planeRadialCoeff (p : PlaneH) (r : ℝ) (y : Plane₂) (n : ℕ) : ℂ :=
  ⟪d.g o₁,radialMode p r y n⟫_ℂ

theorem planeRadialCoeff_zero (hp : d.BestPlane a p) (hy : centered p a.re y) :
    ‖d.planeRadialCoeff p a.re y 0‖ = d.planeHit p := by
  rw [planeRadialCoeff,radialMode_zero hy hp.1.2.1]
  rfl

theorem planeRadialCoeff_one (hp : d.BestPlane a p) (hy : centered p a.re y) :
    d.planeRadialCoeff p a.re y 1 = 0 := by
  rw [planeRadialCoeff,radialMode_one hy hp.1.2.1]
  exact d.best_plane_radial_zero hp hy

theorem planeRadialCoeff_summable (hp : d.BestPlane a p) (hy : centered p a.re y) :
    Summable (fun n : ℕ => ‖d.planeRadialCoeff p a.re y n‖^2) := by
  have hh := (radialMode_orthonormal hy hp.1.2.1).inner_products_summable (d.g o₁)
  simpa only [planeRadialCoeff,norm_inner_symm] using hh

/-- The full complex squared tail is bounded by the actual Gaussian deficit. -/
theorem planeRadialCoeff_tail (hp : d.BestPlane a p) (hy : centered p a.re y) :
    ∃ W : ℝ, HasSum (fun n : ℕ => ‖d.planeRadialCoeff p a.re y (n+2)‖^2) W ∧
      0≤W ∧ W≤1-d.planeHit p^2 := by
  have hs := d.planeRadialCoeff_summable hp hy
  have ht := (summable_nat_add_iff 2).mpr hs
  refine ⟨_,ht.hasSum,tsum_nonneg (fun _ => sq_nonneg _),?_⟩
  have hb := (radialMode_orthonormal hy hp.1.2.1).tsum_inner_products_le (d.g o₁)
  have hb' : (∑' n, ‖d.planeRadialCoeff p a.re y n‖^2) ≤ 1 := by
    simpa only [planeRadialCoeff,norm_inner_symm,d.plane.norm_eq_one,one_pow] using hb
  have he := hs.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    d.planeRadialCoeff_zero hp hy,d.planeRadialCoeff_one hp hy,norm_zero,zero_pow
    (by norm_num : (2:ℕ)≠0),add_zero] at he
  linarith only [he,hb']

/-- Real coefficients suitable for the existing pre-Cauchy `Radial` predicate. -/
theorem planeRadialCoeff_real_tail (hp : d.BestPlane a p) (hy : centered p a.re y) :
    ∃ W : ℝ, HasSum (fun n : ℕ => (d.planeRadialCoeff p a.re y (n+2)).re^2) W ∧
      0≤W ∧ W≤1-d.planeHit p^2 := by
  obtain ⟨W,hW,hW0,hW1⟩ := d.planeRadialCoeff_tail hp hy
  have hb (n : ℕ) : (d.planeRadialCoeff p a.re y (n+2)).re^2 ≤
      ‖d.planeRadialCoeff p a.re y (n+2)‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [sq_nonneg (d.planeRadialCoeff p a.re y (n+2)).im]
  have hs := Summable.of_nonneg_of_le (fun n => sq_nonneg
    (d.planeRadialCoeff p a.re y (n+2)).re) hb hW.summable
  refine ⟨_,hs.hasSum,tsum_nonneg (fun _ => sq_nonneg _),?_⟩
  exact (hasSum_le hb hs.hasSum hW).trans hW1

end Strichartz.Free.Decomposition
