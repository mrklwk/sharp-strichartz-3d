module

public import Strichartz.RadialWitnessRephase
import all Strichartz.RadialWitnessRephase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Removing both constant phase restrictions from the physical pair.
The given Schmidt decomposition and the three-dimensional input are
preserved. No Gaussian shape or arc bound is assumed beyond the stated
pure real-width form and the original closest-Gaussian conditions. -/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock

theorem pure_line_phase {a C : ℂ} {p : LineH} (ha : 0<a.re) (hp : ‖p‖=1)
    (he : ∀ᵐ x : ℝ ∂volume,p x=C*Complex.exp (-a*(x:ℂ)^2/2)) :
    ∃ z : ℂ,‖z‖=1 ∧ p=z • unitPacket ha 0 := by
  let z : ℂ := C*(↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)
  have hn : (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)≠0 := by exact_mod_cast packet_ne ha 0
  have hpz : p=z • unitPacket ha 0 := by
    apply Lp.ext
    filter_upwards [he,Lp.coeFn_smul z (unitPacket ha 0),ground_ae ha] with x hx hy ht
    rw [hx,hy,Pi.smul_apply,smul_eq_mul,ht]
    dsimp only [z]
    field_simp
  refine ⟨z,?_,hpz⟩
  rw [hpz,norm_smul,(unit_width ha 0).1,mul_one] at hp
  exact hp

end Strichartz.Free.Stability.SixProbe.RadialLine
namespace Strichartz.Free.Decomposition
open Gauss Stability.SixProbe Stability.SixProbe.RadialWitness ArcBounds
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem best_plane_phase_pure {p : PlaneH} {a C : ℂ}
    (hp : d.BestPlane a p)
    (he : ∀ᵐ x ∂volume,p x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) :
    ∃ (q : PlaneH) (D : ℂ),d.BestPlane a q ∧ d.planeHit q=d.planeHit p ∧
      ⟪d.g o₁,q⟫_ℂ=(d.planeHit q:ℂ) ∧
      (∀ᵐ x ∂volume,q x=D*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) := by
  let u := ⟪d.g o₁,p⟫_ℂ
  obtain ⟨z,hz,hu⟩ : ∃ z : ℂ,‖z‖=1 ∧ z*u=(‖u‖:ℂ) := by
    by_cases hu : u=0
    · exact ⟨1,norm_one,by simp [hu]⟩
    refine ⟨(‖u‖:ℂ)/u,?_,div_mul_cancel₀ _ hu⟩
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hu)]
  have hh : d.planeHit (z • p)=d.planeHit p := by
    rw [planeHit,inner_smul_right,norm_mul,hz,one_mul]
    rfl
  refine ⟨z • p,z*C,⟨plane_width_unit_phase hp.1 hz,?_⟩,hh,?_,?_⟩
  · rw [hh]
    exact hp.2
  · rw [hh,inner_smul_right]
    exact hu
  · filter_upwards [Lp.coeFn_smul z p,he] with x hx hy
    rw [hx,Pi.smul_apply,smul_eq_mul,hy,mul_assoc]

/-- The physical radial pair for arbitrary constant phases of the two
pure real-width closest Gaussians. Only center/chirp transport and the
separate scalar endpoint construction remain. -/
theorem physical_radial_pair_pure {g : PlaneH} {p : LineH} {r s b T k βL βP : ℝ}
    {CP CL : ℂ} {c : TwoArcs.Data} (hg : d.BestPlane (r:ℂ) g) (hp : d.BestLine (s:ℂ) p)
    (heP : ∀ᵐ x ∂volume,g x=CP*Complex.exp (-(r:ℂ)*(↑‖x‖:ℂ)^2/2))
    (heL : ∀ᵐ x : ℝ ∂volume,p x=CL*Complex.exp (-(s:ℂ)*(x:ℂ)^2/2))
    (hb : 0<b) (hT : 0≤T) (hk : 0≤k) (hβL : 0<βL) (hβP : 0<βP)
    (hc₁ : 0≤c.c₁) (hc₃ : 0≤c.c₃) (hc₄ : 0≤c.c₄) (hq₀ : 0<c.q₀) (hq : c.q₀≤c.q₁) :
    ∃ (L P : ArcBounds.Profile) (v : LineH) (q : PlaneH) (EL EP : ℝ),
      Width (b:ℂ) v ∧ Width (b:ℂ) q ∧ Gaussian (separatedInput q v) ∧
      Radial L (d.miss p) EL (d.arcLine c (Ioc (-T) T)) (d.lineHit v) k ∧
      Radial P (1-d.planeHit g^2) EP (d.arcPlane c (Ioc (-T) T)) (d.planeHit q) k := by
  have hs : 0<s := hp.1.2.1
  obtain ⟨z,hz,hpz⟩ := RadialLine.pure_line_phase (a:=(s:ℂ)) hs hp.1.1 heL
  let d' := d.rephase hz
  have hp' : d'.BestLine (s:ℂ) (Gauss.Line.Fock.unitPacket (a:=(s:ℂ)) hs 0) := by
    apply d.rephase_bestLine hz
    rw [←hpz]
    exact hp
  have hg' : d'.BestPlane (r:ℂ) g := d.rephase_bestPlane hz hg
  obtain ⟨g',C,hg'',hh,hphase,he⟩ := d'.best_plane_phase_pure hg' heP
  obtain ⟨L,P,v,q,EL,EP,hv,hq',hG,hL,hP⟩ :=
    d'.physical_radial_pair (βL:=βL) (βP:=βP) hg'' hs hp' he hphase hb hT hk hβL hβP hc₁ hc₃ hc₄ hq₀ hq
  have hm : d'.miss (Gauss.Line.Fock.unitPacket (a:=(s:ℂ)) hs 0)=d.miss p := by
    rw [show d'=d.rephase hz from rfl,d.rephase_miss,hpz]
    simp only [miss,lineHit,inner_smul_right,norm_mul,hz,one_mul]
  have hh' : d'.planeHit g'=d.planeHit g := hh.trans (d.rephase_planeHit hz g)
  rw [hm] at hL
  rw [hh'] at hP
  simp only [show d'=d.rephase hz from rfl,d.rephase_arcLine,d.rephase_arcPlane,
    d.rephase_lineHit,d.rephase_planeHit] at hL hP
  exact ⟨L,P,v,q,EL,EP,hv,hq',hG,hL,hP⟩

end Strichartz.Free.Decomposition
