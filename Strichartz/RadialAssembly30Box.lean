module

public import Strichartz.RadialAssembly30TrimPure
import all Strichartz.RadialAssembly30TrimPure
public import Strichartz.RadialAssembly30Complement
import all Strichartz.RadialAssembly30Complement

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

theorem physical_radial_pair_box {g : PlaneH} {p : LineH} {r s x x₀ z k βL βP ηL ηP : ℝ}
    {CP CL : ℂ} {c : TwoArcs.Data} (hg : d.BestPlane (r:ℂ) g) (hp : d.BestLine (s:ℂ) p)
    (heP : ∀ᵐ x ∂volume,g x=CP*Complex.exp (-(r:ℂ)*(↑‖x‖:ℂ)^2/2))
    (heL : ∀ᵐ x : ℝ ∂volume,p x=CL*Complex.exp (-(s:ℂ)*(x:ℂ)^2/2))
    (hcoord : r=ratioWidth s x) (hx₀ : 0≤x₀) (h₀ : x₀≤x) (hx1 : x<1)
    (hz : 0≤z) (hz1 : z≤1)
    (hηL : 0≤ηL) (hηP : 0≤ηP) (hk : 0≤k) (hβL : 0<βL) (hβP : 0<βP)
    (hc₁ : 0≤c.c₁) (hc₃ : 0≤c.c₃) (hc₄ : 0≤c.c₄) (hq₀ : 0<c.q₀) (hq : c.q₀≤c.q₁) :
    ∃ (L P : ArcBounds.Profile) (v : LineH) (q : PlaneH) (EL EP : ℝ),
      Width (testWidth s x z:ℂ) v ∧ Width (testWidth s x z:ℂ) q ∧ Gaussian (separatedInput q v) ∧
      Radial L (d.miss p) EL (d.arcLine c (Ioc (-geometricCutoff s x) (geometricCutoff s x))) (d.lineHit v) k ∧
      Radial P (1-d.planeHit g^2) EP (d.arcPlane c (Ioc (-geometricCutoff s x) (geometricCutoff s x))) (d.planeHit q) k ∧
      L.C = TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2)*(6*c.c₃*ηL^5+10*c.c₄*ηL^9)*
        (tableAngle x₀/π)+k*√(√(1-(lineParameter x z)^2)) ∧
      L.N^2 = ∑' n : ℕ,RadialLine.lineTailCoeff (TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2))
        (c.c₃*ηL^5) (c.c₄*ηL^9) (π-tableAngle x₀) k (lineParameter x z) n^2 ∧
      L.b = βL ∧
      P.C = 4*(TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)*ηP^3)*tableAngle x₀/π+
        k*√(1-((-z*x))^2) ∧
      P.N^2 = ∑' n : ℕ,planeTailCoeff (TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)*ηP^3)
        (tableAngle x₀) k ((-z*x)) n^2 ∧
      P.b = βP ∧
      EL = -(TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2))*(5*c.c₃*ηL^6+9*c.c₄*ηL^10)*
        (tableAngle x₀/π) ∧
      EP = -3*(TwoArcs.α*2*c.c₁*(c.q₁-c.q₀))*ηP^4*tableAngle x₀/π := by
  have hs : 0<s := hp.1.2.1
  have hx : 0≤x := hx₀.trans h₀
  have hx₀1 : x₀<1 := h₀.trans_lt hx1
  have hφ : 0<tableAngle x₀ := by
    unfold tableAngle
    have hh := arctan_nonneg.mpr hx₀
    positivity
  have hφ1 := tableAngle_lt_pi hx₀1
  have hIP := (box_arcs hs hx hx1 h₀).1
  rw [←hcoord] at hIP
  have hIL := (box_arcs hs hx hx1 h₀).2
  obtain ⟨L,P,v,q,EL,EP,hv,hq',hG,hL,hP,hLC,hLN,hLb,hPC,hPN,hPb,hEL,hEP⟩ :=
    d.physical_radial_pair_pure_trimmed (b:=testWidth s x z)
      (T:=geometricCutoff s x) (φL:=π-tableAngle x₀) (φP:=tableAngle x₀)
      hg hp heP heL hηL hηP (testWidth_pos hs hx hx1 hz hz1)
      (geometricCutoff_nonneg hs hx hx1) hk hβL hβP
      (by linarith) (by linarith) hφ.le hφ1 hIP hIL hc₁ hc₃ hc₄ hq₀ hq
  have hLparam := targetParameter_line hs hx hx1 hz hz1
  have hPparam : targetParameter r (testWidth s x z)=-z*x := by
    rw [hcoord]
    exact targetParameter_plane hs hx hx1 hz hz1
  have hmass : 1-(π-tableAngle x₀)/π=tableAngle x₀/π := by field_simp; ring
  rw [hLparam,hmass] at hLC
  rw [hLparam] at hLN
  rw [hPparam] at hPC hPN
  rw [hmass] at hEL
  exact ⟨L,P,v,q,EL,EP,hv,hq',hG,hL,hP,hLC,hLN,hLb,hPC,hPN,hPb,hEL,hEP⟩

end Strichartz.Free.Decomposition
