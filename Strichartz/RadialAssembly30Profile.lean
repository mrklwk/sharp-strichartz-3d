module

public import Strichartz.RadialAssembly30Arc
import all Strichartz.RadialAssembly30Arc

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
theorem physical_plane_radial_amplitude {p : PlaneH} {r φ z k β η : ℝ} {C : ℂ} {c : TwoArcs.Data}
    (hp : d.BestPlane (r:ℂ) p)
    (he : ∀ᵐ x ∂volume,p x=C*Complex.exp (-(r:ℂ)*(↑‖x‖:ℂ)^2/2))
    (hphase : ⟪d.g o₁,p⟫_ℂ=(d.planeHit p:ℂ))
    (hη : 0≤η) (hφ : 0≤φ) (hφ1 : φ<π) (hz : |z|<1) (hk : 0≤k) (hβ : 0<β)
    (hc : 0≤c.c₁) (hq : c.q₀≤c.q₁) :
    let A := TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)
    let hA : 0≤A := by
      have hh : 0≤c.q₁-c.q₀ := sub_nonneg.mpr hq
      unfold A TwoArcs.α
      positivity
    Radial (planeProfile (A*η^3) φ k z β (mul_nonneg hA (pow_nonneg hη _)) hφ hk hβ) (1-d.planeHit p^2)
      (-3*A*η^4*φ/π) (d.arcPlane c (physicalArc r φ))
      (d.planeHit (normalized p r 0 (z:ℂ))) k := by
  intro A hA
  have hr : 0<r := hp.1.2.1
  have hcenter : centered p r 0 := pure_gaussian_centered (a := (r:ℂ)) (C := C) hr hp.1.1 he
  let B := 4*(A*η^3)*φ/π+k*√(1-z^2)
  let T := 4*(A*η^3)*(arcDisk (d.g o₁) p r 0 (1/2) φ).re+
    k*√(1-z^2)*(⟪d.g o₁,disk p r 0 (z:ℂ)⟫_ℂ).re
  let U := ∑' n : ℕ,planeTailCoeff (A*η^3) φ k z n^2
  obtain ⟨W,hW,hW0,hW1⟩ := d.planeRadialCoeff_real_tail hp hcenter
  have hs : HasSum (fun n : ℕ => planeTestCoeff (A*η^3) φ k z n*
      (d.planeRadialCoeff p r 0 n).re) T := planeTestCoeff_hasSum (d.g o₁) hcenter hr hφ hz (A*η^3) k
  have hzero : (d.planeRadialCoeff p r 0 0).re=d.planeHit p := by
    rw [planeRadialCoeff,radialMode_zero hcenter hr,hphase,Complex.ofReal_re]
  have hone : (d.planeRadialCoeff p r 0 1).re=0 := by
    have hh := d.planeRadialCoeff_one hp hcenter
    change d.planeRadialCoeff p r 0 1=0 at hh
    rw [hh,Complex.zero_re]
  have ht : HasSum (fun n : ℕ => planeTailCoeff (A*η^3) φ k z n*
      (d.planeRadialCoeff p r 0 (n+2)).re) (T-B*d.planeHit p) := by
    change HasSum (fun n : ℕ => planeTestCoeff (A*η^3) φ k z (n+2)*
      (d.planeRadialCoeff p r 0 (n+2)).re) (T-B*d.planeHit p)
    rw [hasSum_nat_add_iff (f:=fun n => planeTestCoeff (A*η^3) φ k z n*
      (d.planeRadialCoeff p r 0 n).re) 2]
    convert hs using 1
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hzero,hone,mul_zero,add_zero,
      planeTestCoeff_zero]
    dsimp only [B]
    ring
  have hf := real_square_summable (planeTailCoeff_summable (A*η^3) φ k hz)
  refine ⟨planeTailCoeff (A*η^3) φ k z,fun n => (d.planeRadialCoeff p r 0 (n+2)).re,
    U,W,T-B*d.planeHit p,B,hf.hasSum,hW,ht,?_,hW1,le_rfl,?_⟩
  · exact le_of_eq (Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg (planeTailCoeff (A*η^3) φ k z n))).symm
  have hpnonneg : 0≤d.planeHit p := norm_nonneg _
  rw [show 1-(1-d.planeHit p^2)=d.planeHit p^2 by ring,Real.sqrt_sq hpnonneg]
  have harc := d.arcPlane_radial_amplitude hr hp.1.1 hη he hφ hφ1 hc hq
  have htest : √(1-z^2)*(⟪d.g o₁,disk p r 0 (z:ℂ)⟫_ℂ).re≤
      d.planeHit (normalized p r 0 (z:ℂ)) := by
    have hh := overlap_real_lower (d.g o₁) hcenter hr (z:=(z:ℂ)) (by simpa using hz)
    simpa only [planeHit,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hh
  have hk' := mul_le_mul_of_nonneg_left htest hk
  dsimp only [T,B]
  dsimp only [A] at harc ⊢
  convert add_le_add harc hk' using 1 <;> ring



open Stability.SixProbe.RadialLine
/-- Exact line radial witness; its error norm is the convergent, physical
Hermite coefficient norm, not an assumed or numerically checked bound. -/
theorem physical_line_radial_amplitude {r φ z k β η : ℝ} {c : TwoArcs.Data}
    (hr : 0<r) (hp : d.BestLine (r:ℂ) (Gauss.Line.Fock.unitPacket (a:=(r:ℂ)) hr 0))
    (hη : 0≤η) (hφ : 0≤φ) (hφ1 : φ<π) (hz : |z|<1) (hk : 0≤k) (hβ : 0<β)
    (hc₃ : 0≤c.c₃) (hc₄ : 0≤c.c₄) (hq₀ : 0<c.q₀) (hq : c.q₀≤c.q₁) :
    let A := TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2)
    let hA : 0≤A := by
      have hi : c.q₁⁻¹≤c.q₀⁻¹ := inv_anti₀ hq₀ hq
      have hh : c.q₁⁻¹^2≤c.q₀⁻¹^2 := pow_le_pow_left₀ (inv_nonneg.mpr (hq₀.trans_le hq).le) hi 2
      exact mul_nonneg (by norm_num [TwoArcs.α]) (sub_nonneg.mpr hh)
    Radial (lineProfile A (c.c₃*η^5) (c.c₄*η^9) φ k z β hA (mul_nonneg hc₃ (pow_nonneg hη _)) (mul_nonneg hc₄ (pow_nonneg hη _)) hφ1.le hk hβ)
      (d.miss (Gauss.Line.Fock.unitPacket (a:=(r:ℂ)) hr 0))
      (-A*(5*c.c₃*η^6+9*c.c₄*η^10)*(1-φ/π)) (d.arcLine c (RadialWitness.physicalArc r φ))
      (d.lineHit (normalized (a:=(r:ℂ)) hr (by simpa using hz : ‖(z:ℂ)‖<1))) k := by
  intro A hA
  let p := Gauss.Line.Fock.unitPacket (a:=(r:ℂ)) hr 0
  let B := A*(6*(c.c₃*η^5)+10*(c.c₄*η^9))*(1-φ/π)+k*√(√(1-z^2))
  let T := A*(6*(c.c₃*η^5)*(⟪d.v o₁,p⟫_ℂ-arcDisk (a:=(r:ℂ)) (d.v o₁) hr (2/3) φ).re+
    10*(c.c₄*η^9)*(⟪d.v o₁,p⟫_ℂ-arcDisk (a:=(r:ℂ)) (d.v o₁) hr (2/5) φ).re)+
    k*√(√(1-z^2))*(⟪d.v o₁,disk (a:=(r:ℂ)) hr (by simpa using hz : ‖(z:ℂ)‖<1)⟫_ℂ).re
  let U := ∑' n : ℕ,lineTailCoeff A (c.c₃*η^5) (c.c₄*η^9) φ k z n^2
  obtain ⟨W,hW,hW0,hW1⟩ := d.lineRadialCoeff_real_tail (a:=(r:ℂ)) hr hp
  have hs : HasSum (fun n : ℕ => lineTestCoeff A (c.c₃*η^5) (c.c₄*η^9) φ k z n*
      (d.lineRadialCoeff (a:=(r:ℂ)) hr n).re) T :=
    lineTestCoeff_hasSum (a:=(r:ℂ)) (d.v o₁) hr hφ hz A (c.c₃*η^5) (c.c₄*η^9) k
  have hzero : (d.lineRadialCoeff (a:=(r:ℂ)) hr 0).re=d.lineHit p := by
    rw [d.lineRadialCoeff_zero (a:=(r:ℂ)) hr hp,Complex.ofReal_re]
  have hone : (d.lineRadialCoeff (a:=(r:ℂ)) hr 1).re=0 := by
    rw [d.lineRadialCoeff_one (a:=(r:ℂ)) hr hp,Complex.zero_re]
  have ht : HasSum (fun n : ℕ => lineTailCoeff A (c.c₃*η^5) (c.c₄*η^9) φ k z n*
      (d.lineRadialCoeff (a:=(r:ℂ)) hr (n+2)).re) (T-B*d.lineHit p) := by
    change HasSum (fun n : ℕ => lineTestCoeff A (c.c₃*η^5) (c.c₄*η^9) φ k z (n+2)*
      (d.lineRadialCoeff (a:=(r:ℂ)) hr (n+2)).re) (T-B*d.lineHit p)
    rw [hasSum_nat_add_iff (f:=fun n => lineTestCoeff A (c.c₃*η^5) (c.c₄*η^9) φ k z n*
      (d.lineRadialCoeff (a:=(r:ℂ)) hr n).re) 2]
    convert hs using 1
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hzero,hone,mul_zero,add_zero,
      lineTestCoeff_zero]
    dsimp only [B]
    ring
  have hf := RadialWitness.real_square_summable (lineTailCoeff_summable A (c.c₃*η^5) (c.c₄*η^9) φ k hz)
  refine ⟨lineTailCoeff A (c.c₃*η^5) (c.c₄*η^9) φ k z,fun n => (d.lineRadialCoeff (a:=(r:ℂ)) hr (n+2)).re,
    U,W,T-B*d.lineHit p,B,hf.hasSum,hW,ht,?_,hW1,le_rfl,?_⟩
  · exact le_of_eq (Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg (lineTailCoeff A (c.c₃*η^5) (c.c₄*η^9) φ k z n))).symm
  have hpnonneg : 0≤d.lineHit p := norm_nonneg _
  rw [miss,show 1-(1-d.lineHit p^2)=d.lineHit p^2 by ring,Real.sqrt_sq hpnonneg]
  have harc := d.arcLine_radial_amplitude hr hη hφ hφ1 hc₃ hc₄ hq₀ hq
  have htest : √(√(1-z^2))*(⟪d.v o₁,disk (a:=(r:ℂ)) hr (by simpa using hz : ‖(z:ℂ)‖<1)⟫_ℂ).re≤
      d.lineHit (normalized (a:=(r:ℂ)) hr (by simpa using hz : ‖(z:ℂ)‖<1)) := by
    have hh := overlap_real_lower (a:=(r:ℂ)) (d.v o₁) hr (by simpa using hz : ‖(z:ℂ)‖<1)
    simpa only [lineHit,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hh
  have hk' := mul_le_mul_of_nonneg_left htest hk
  dsimp only [T,B,p]
  dsimp only [A] at harc ⊢
  convert add_le_add harc hk' using 1 <;> ring


end Strichartz.Free.Decomposition
