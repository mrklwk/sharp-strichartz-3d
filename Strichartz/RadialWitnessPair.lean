module

public import Strichartz.RadialWitnessCommonWidth
import all Strichartz.RadialWitnessCommonWidth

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
theorem physical_radial_pair {g : PlaneH} {r s b T k βL βP : ℝ} {C : ℂ} {c : TwoArcs.Data}
    (hg : d.BestPlane (r:ℂ) g) (hs : 0<s)
    (hp : d.BestLine (s:ℂ) (Gauss.Line.Fock.unitPacket (a:=(s:ℂ)) hs 0))
    (he : ∀ᵐ x ∂volume,g x=C*Complex.exp (-(r:ℂ)*(↑‖x‖:ℂ)^2/2))
    (hphase : ⟪d.g o₁,g⟫_ℂ=(d.planeHit g:ℂ))
    (hb : 0<b) (hT : 0≤T) (hk : 0≤k) (hβL : 0<βL) (hβP : 0<βP)
    (hc₁ : 0≤c.c₁) (hc₃ : 0≤c.c₃) (hc₄ : 0≤c.c₄) (hq₀ : 0<c.q₀) (hq : c.q₀≤c.q₁) :
    ∃ (L P : ArcBounds.Profile) (v : LineH) (q : PlaneH) (EL EP : ℝ),
      Width (b:ℂ) v ∧ Width (b:ℂ) q ∧ Gaussian (separatedInput q v) ∧
      Radial L (d.miss (Gauss.Line.Fock.unitPacket (a:=(s:ℂ)) hs 0)) EL
        (d.arcLine c (Ioc (-T) T)) (d.lineHit v) k ∧
      Radial P (1-d.planeHit g^2) EP (d.arcPlane c (Ioc (-T) T)) (d.planeHit q) k := by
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
  let L := RadialLine.lineProfile AL c.c₃ c.c₄ φL k zL βL hAL hc₃ hc₄ hφL1.le hk hβL
  let P := planeProfile AP φP k zP βP hAP hφP hk hβP
  let v := RadialLine.normalized (a:=(s:ℂ)) hs (by simpa using hzL : ‖(zL:ℂ)‖<1)
  let q := normalized g r 0 (zP:ℂ)
  have hw := distinct_base_common_test hg.1 hc hs hb
  have hl := d.physical_line_radial (c:=c) hs hp hφL hφL1 hzL hk hβL hc₃ hc₄ hq₀ hq
  have hpl := d.physical_plane_radial (c:=c) hg he hphase hφP hφP1 hzP hk hβP hc₁ hq
  change Radial L (d.miss (Gauss.Line.Fock.unitPacket (a:=(s:ℂ)) hs 0))
    (-AL*(5*c.c₃+9*c.c₄)*(1-φL/π)) (d.arcLine c (physicalArc s φL)) (d.lineHit v) k at hl
  change Radial P (1-d.planeHit g^2) (-3*AP*φP/π)
    (d.arcPlane c (physicalArc r φP)) (d.planeHit q) k at hpl
  rw [show physicalArc s φL=Ioc (-T) T from physicalArc_cutoff hs T] at hl
  rw [show physicalArc r φP=Ioc (-T) T from physicalArc_cutoff hr T] at hpl
  exact ⟨L,P,v,q,_,_,hw.2.1,hw.1,hw.2.2,hl,hpl⟩

end Strichartz.Free.Decomposition
