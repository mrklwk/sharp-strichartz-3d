module

public import Strichartz.RadialAssembly30Profile
import all Strichartz.RadialAssembly30Profile

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Both genuine pre-Cauchy bounds on one physical time arc, with one
specified Gaussian width. This supplies the physical part of the radial
rectangle in pure real-width coordinates; endpoint Checks are separate. -/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Decomposition
open Gauss Stability.SixProbe Stability.SixProbe.RadialWitness ArcBounds
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

/-- Simultaneous physical radial witnesses for two different real base
widths. The cutoff, target width, multiplier and tangent parameters are
explicitly freely chosen; no radial inequality is a hypothesis. -/
theorem physical_radial_pair_amplitude {g : PlaneH} {r s b T k βL βP ηL ηP : ℝ} {C : ℂ} {c : TwoArcs.Data}
    (hg : d.BestPlane (r:ℂ) g) (hs : 0<s)
    (hp : d.BestLine (s:ℂ) (Gauss.Line.Fock.unitPacket (a:=(s:ℂ)) hs 0))
    (he : ∀ᵐ x ∂volume,g x=C*Complex.exp (-(r:ℂ)*(↑‖x‖:ℂ)^2/2))
    (hphase : ⟪d.g o₁,g⟫_ℂ=(d.planeHit g:ℂ))
    (hηL : 0≤ηL) (hηP : 0≤ηP) (hb : 0<b) (hT : 0≤T) (hk : 0≤k) (hβL : 0<βL) (hβP : 0<βP)
    (hc₁ : 0≤c.c₁) (hc₃ : 0≤c.c₃) (hc₄ : 0≤c.c₄) (hq₀ : 0<c.q₀) (hq : c.q₀≤c.q₁) :
    ∃ (L P : ArcBounds.Profile) (v : LineH) (q : PlaneH) (EL EP : ℝ),
      Width (b:ℂ) v ∧ Width (b:ℂ) q ∧ Gaussian (separatedInput q v) ∧
      Radial L (d.miss (Gauss.Line.Fock.unitPacket (a:=(s:ℂ)) hs 0)) EL
        (d.arcLine c (Ioc (-T) T)) (d.lineHit v) k ∧
      Radial P (1-d.planeHit g^2) EP (d.arcPlane c (Ioc (-T) T)) (d.planeHit q) k ∧
      L.C = TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2)*(6*c.c₃*ηL^5+10*c.c₄*ηL^9)*
        (1-cutoffAngle s T/π)+k*√(√(1-(targetParameter s b)^2)) ∧
      L.N^2 = ∑' n : ℕ,RadialLine.lineTailCoeff (TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2))
        (c.c₃*ηL^5) (c.c₄*ηL^9) (cutoffAngle s T) k (targetParameter s b) n^2 ∧
      L.b = βL ∧
      P.C = 4*(TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)*ηP^3)*cutoffAngle r T/π+
        k*√(1-(targetParameter r b)^2) ∧
      P.N^2 = ∑' n : ℕ,planeTailCoeff (TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)*ηP^3)
        (cutoffAngle r T) k (targetParameter r b) n^2 ∧
      P.b = βP ∧
      EL = -(TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2))*(5*c.c₃*ηL^6+9*c.c₄*ηL^10)*
        (1-cutoffAngle s T/π) ∧
      EP = -3*(TwoArcs.α*2*c.c₁*(c.q₁-c.q₀))*ηP^4*cutoffAngle r T/π := by
  have hr : 0<r := hg.1.2.1
  have hc : centered g r 0 := pure_gaussian_centered (a := (r:ℂ)) (C := C) hr hg.1.1 he
  let zL := targetParameter s b
  let zP := targetParameter r b
  have hzL : |zL|<1 := targetParameter_range hs hb
  have hzP : |zP|<1 := targetParameter_range hr hb
  let φL := cutoffAngle s T
  let φP := cutoffAngle r T
  have hφL : 0≤φL := cutoffAngle_nonneg hs hT
  have hφP : 0≤φP := cutoffAngle_nonneg hr hT
  have hφL1 : φL<π := cutoffAngle_lt_pi s T
  have hφP1 : φP<π := cutoffAngle_lt_pi r T
  let AL := TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2)
  let AP := TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)
  have hAL : 0≤AL := by
    have hi : c.q₁⁻¹≤c.q₀⁻¹ := inv_anti₀ hq₀ hq
    have hh : c.q₁⁻¹^2≤c.q₀⁻¹^2 := pow_le_pow_left₀ (inv_nonneg.mpr (hq₀.trans_le hq).le) hi 2
    exact mul_nonneg (by norm_num [TwoArcs.α]) (sub_nonneg.mpr hh)
  have hAP : 0≤AP := by
    have hh : 0≤c.q₁-c.q₀ := sub_nonneg.mpr hq
    unfold AP TwoArcs.α
    positivity
  let L := RadialLine.lineProfile AL (c.c₃*ηL^5) (c.c₄*ηL^9) φL k zL βL hAL (mul_nonneg hc₃ (pow_nonneg hηL _)) (mul_nonneg hc₄ (pow_nonneg hηL _)) hφL1.le hk hβL
  let P := planeProfile (AP*ηP^3) φP k zP βP (mul_nonneg hAP (pow_nonneg hηP _)) hφP hk hβP
  let v := RadialLine.normalized (a:=(s:ℂ)) hs (by simpa using hzL : ‖(zL:ℂ)‖<1)
  let q := normalized g r 0 (zP:ℂ)
  have hw := distinct_base_common_test hg.1 hc hs hb
  have hl := d.physical_line_radial_amplitude (c:=c) hs hp hηL hφL hφL1 hzL hk hβL hc₃ hc₄ hq₀ hq
  have hpl := d.physical_plane_radial_amplitude (c:=c) hg he hphase hηP hφP hφP1 hzP hk hβP hc₁ hq
  change Radial L (d.miss (Gauss.Line.Fock.unitPacket (a:=(s:ℂ)) hs 0))
    (-AL*(5*c.c₃*ηL^6+9*c.c₄*ηL^10)*(1-φL/π)) (d.arcLine c (physicalArc s φL)) (d.lineHit v) k at hl
  change Radial P (1-d.planeHit g^2) (-3*AP*ηP^4*φP/π)
    (d.arcPlane c (physicalArc r φP)) (d.planeHit q) k at hpl
  rw [show physicalArc s φL=Ioc (-T) T from physicalArc_cutoff hs T] at hl
  rw [show physicalArc r φP=Ioc (-T) T from physicalArc_cutoff hr T] at hpl
  refine ⟨L,P,v,q,_,_,hw.2.1,hw.1,hw.2.2,hl,hpl,?_,?_,rfl,rfl,?_,rfl,rfl,rfl⟩
  · dsimp only [L,RadialLine.lineProfile,AL,φL,zL]
    ring
  · exact Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg _)
  · exact Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg _)

end Strichartz.Free.Decomposition
