module

public import Strichartz.RadialAssembly30TrimPair
import all Strichartz.RadialAssembly30TrimPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The explicit amplitude-dependent scalar profiles for arbitrary constant
phases of two pure real-width closest Gaussians. -/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Decomposition
open Gauss Stability.SixProbe Stability.SixProbe.RadialWitness ArcBounds
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem physical_radial_pair_pure_trimmed {g : PlaneH} {p : LineH} {r s b T k βL βP ηL ηP φL φP : ℝ}
    {CP CL : ℂ} {c : TwoArcs.Data} (hg : d.BestPlane (r:ℂ) g) (hp : d.BestLine (s:ℂ) p)
    (heP : ∀ᵐ x ∂volume,g x=CP*Complex.exp (-(r:ℂ)*(↑‖x‖:ℂ)^2/2))
    (heL : ∀ᵐ x : ℝ ∂volume,p x=CL*Complex.exp (-(s:ℂ)*(x:ℂ)^2/2))
    (hηL : 0≤ηL) (hηP : 0≤ηP) (hb : 0<b) (hT : 0≤T) (hk : 0≤k) (hβL : 0<βL) (hβP : 0<βP)
    (hφL : 0≤φL) (hφL1 : φL<π) (hφP : 0≤φP) (hφP1 : φP<π)
    (hIP : physicalArc r φP⊆Ioc (-T) T) (hIL : Ioc (-T) T⊆physicalArc s φL)
    (hc₁ : 0≤c.c₁) (hc₃ : 0≤c.c₃) (hc₄ : 0≤c.c₄) (hq₀ : 0<c.q₀) (hq : c.q₀≤c.q₁) :
    ∃ (L P : ArcBounds.Profile) (v : LineH) (q : PlaneH) (EL EP : ℝ),
      Width (b:ℂ) v ∧ Width (b:ℂ) q ∧ Gaussian (separatedInput q v) ∧
      Radial L (d.miss p) EL (d.arcLine c (Ioc (-T) T)) (d.lineHit v) k ∧
      Radial P (1-d.planeHit g^2) EP (d.arcPlane c (Ioc (-T) T)) (d.planeHit q) k ∧
      L.C = TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2)*(6*c.c₃*ηL^5+10*c.c₄*ηL^9)*
        (1-φL/π)+k*√(√(1-(targetParameter s b)^2)) ∧
      L.N^2 = ∑' n : ℕ,RadialLine.lineTailCoeff (TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2))
        (c.c₃*ηL^5) (c.c₄*ηL^9) (φL) k (targetParameter s b) n^2 ∧
      L.b = βL ∧
      P.C = 4*(TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)*ηP^3)*φP/π+
        k*√(1-(targetParameter r b)^2) ∧
      P.N^2 = ∑' n : ℕ,planeTailCoeff (TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)*ηP^3)
        (φP) k (targetParameter r b) n^2 ∧
      P.b = βP ∧
      EL = -(TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2))*(5*c.c₃*ηL^6+9*c.c₄*ηL^10)*
        (1-φL/π) ∧
      EP = -3*(TwoArcs.α*2*c.c₁*(c.q₁-c.q₀))*ηP^4*φP/π := by
  have hs : 0<s := hp.1.2.1
  obtain ⟨z,hz,hpz⟩ := RadialLine.pure_line_phase (a:=(s:ℂ)) hs hp.1.1 heL
  let d' := d.rephase hz
  have hp' : d'.BestLine (s:ℂ) (Gauss.Line.Fock.unitPacket (a:=(s:ℂ)) hs 0) := by
    apply d.rephase_bestLine hz
    rw [←hpz]
    exact hp
  have hg' : d'.BestPlane (r:ℂ) g := d.rephase_bestPlane hz hg
  obtain ⟨g',C,hg'',hh,hphase,he⟩ := d'.best_plane_phase_pure hg' heP
  obtain ⟨L,P,v,q,EL,EP,hv,hq',hG,hL,hP,hrest⟩ :=
    d'.physical_radial_pair_trimmed (βL:=βL) (βP:=βP) hg'' hs hp' he hphase hηL hηP hb hT hk hβL hβP hφL hφL1 hφP hφP1 hIP hIL hc₁ hc₃ hc₄ hq₀ hq
  have hm : d'.miss (Gauss.Line.Fock.unitPacket (a:=(s:ℂ)) hs 0)=d.miss p := by
    rw [show d'=d.rephase hz from rfl,d.rephase_miss,hpz]
    simp only [miss,lineHit,inner_smul_right,norm_mul,hz,one_mul]
  have hh' : d'.planeHit g'=d.planeHit g := hh.trans (d.rephase_planeHit hz g)
  rw [hm] at hL
  rw [hh'] at hP
  simp only [show d'=d.rephase hz from rfl,d.rephase_arcLine,d.rephase_arcPlane,
    d.rephase_lineHit,d.rephase_planeHit] at hL hP
  exact ⟨L,P,v,q,EL,EP,hv,hq',hG,hL,hP,hrest⟩


end Strichartz.Free.Decomposition
