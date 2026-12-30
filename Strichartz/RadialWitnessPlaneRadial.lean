module

public import Strichartz.RadialWitnessPlaneProfile
import all Strichartz.RadialWitnessPlaneProfile

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The physical planar time arc and a specified common Gaussian test
supply the existing pre-Cauchy `Radial` predicate. The profile uses its
exact convergent coefficient norm, with no endpoint certificate assumed. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Decomposition
open Gauss Stability.SixProbe Stability.SixProbe.RadialWitness ArcBounds
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

/-- Exact planar radial witness in normalized real-width coordinates.
Arbitrary center/chirp normalization and usable scalar profile enclosures
remain separate obligations in the complete time-bound theorem. -/
theorem physical_plane_radial {p : PlaneH} {r φ z k β : ℝ} {C : ℂ} {c : TwoArcs.Data}
    (hp : d.BestPlane (r:ℂ) p)
    (he : ∀ᵐ x ∂volume,p x=C*Complex.exp (-(r:ℂ)*(↑‖x‖:ℂ)^2/2))
    (hphase : ⟪d.g o₁,p⟫_ℂ=(d.planeHit p:ℂ))
    (hφ : 0≤φ) (hφ1 : φ<π) (hz : |z|<1) (hk : 0≤k) (hβ : 0<β)
    (hc : 0≤c.c₁) (hq : c.q₀≤c.q₁) :
    let A := TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)
    let hA : 0≤A := by
      have hh : 0≤c.q₁-c.q₀ := sub_nonneg.mpr hq
      unfold A TwoArcs.α
      positivity
    Radial (planeProfile A φ k z β hA hφ hk hβ) (1-d.planeHit p^2)
      (-3*A*φ/π) (d.arcPlane c (physicalArc r φ))
      (d.planeHit (normalized p r 0 (z:ℂ))) k := by
  intro A hA
  have hr : 0<r := hp.1.2.1
  have hcenter : centered p r 0 := pure_gaussian_centered (a := (r:ℂ)) (C := C) hr hp.1.1 he
  let B := 4*A*φ/π+k*√(1-z^2)
  let T := 4*A*(arcDisk (d.g o₁) p r 0 (1/2) φ).re+
    k*√(1-z^2)*(⟪d.g o₁,disk p r 0 (z:ℂ)⟫_ℂ).re
  let U := ∑' n : ℕ,planeTailCoeff A φ k z n^2
  obtain ⟨W,hW,hW0,hW1⟩ := d.planeRadialCoeff_real_tail hp hcenter
  have hs : HasSum (fun n : ℕ => planeTestCoeff A φ k z n*
      (d.planeRadialCoeff p r 0 n).re) T := planeTestCoeff_hasSum (d.g o₁) hcenter hr hφ hz A k
  have hzero : (d.planeRadialCoeff p r 0 0).re=d.planeHit p := by
    rw [planeRadialCoeff,radialMode_zero hcenter hr,hphase,Complex.ofReal_re]
  have hone : (d.planeRadialCoeff p r 0 1).re=0 := by
    have hh := d.planeRadialCoeff_one hp hcenter
    change d.planeRadialCoeff p r 0 1=0 at hh
    rw [hh,Complex.zero_re]
  have ht : HasSum (fun n : ℕ => planeTailCoeff A φ k z n*
      (d.planeRadialCoeff p r 0 (n+2)).re) (T-B*d.planeHit p) := by
    change HasSum (fun n : ℕ => planeTestCoeff A φ k z (n+2)*
      (d.planeRadialCoeff p r 0 (n+2)).re) (T-B*d.planeHit p)
    rw [hasSum_nat_add_iff (f:=fun n => planeTestCoeff A φ k z n*
      (d.planeRadialCoeff p r 0 n).re) 2]
    convert hs using 1
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hzero,hone,mul_zero,add_zero,
      planeTestCoeff_zero]
    dsimp only [B]
    ring
  have hf := real_square_summable (planeTailCoeff_summable A φ k hz)
  refine ⟨planeTailCoeff A φ k z,fun n => (d.planeRadialCoeff p r 0 (n+2)).re,
    U,W,T-B*d.planeHit p,B,hf.hasSum,hW,ht,?_,hW1,le_rfl,?_⟩
  · exact le_of_eq (Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg (planeTailCoeff A φ k z n))).symm
  have hpnonneg : 0≤d.planeHit p := norm_nonneg _
  rw [show 1-(1-d.planeHit p^2)=d.planeHit p^2 by ring,Real.sqrt_sq hpnonneg]
  have harc := d.arcPlane_radial hr hp.1.1 he hφ hφ1 hc hq
  have htest : √(1-z^2)*(⟪d.g o₁,disk p r 0 (z:ℂ)⟫_ℂ).re≤
      d.planeHit (normalized p r 0 (z:ℂ)) := by
    have hh := overlap_real_lower (d.g o₁) hcenter hr (z:=(z:ℂ)) (by simpa using hz)
    simpa only [planeHit,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hh
  have hk' := mul_le_mul_of_nonneg_left htest hk
  dsimp only [T,B]
  dsimp only [A] at harc ⊢
  convert add_le_add harc hk' using 1 <;> ring

end Strichartz.Free.Decomposition
