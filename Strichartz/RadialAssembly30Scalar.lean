module

public import Strichartz.RadialAssembly30Normalize
import all Strichartz.RadialAssembly30Normalize
public import Strichartz.RadialScalar30Plane
import all Strichartz.RadialScalar30Plane
public import Strichartz.RadialScalar30Line
import all Strichartz.RadialScalar30Line

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A scalar certificate interface for each physical box. The only unbounded
coefficient sums have already been replaced by the proved finite tail formulas. -/
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory Real Set
namespace Strichartz.ArcBounds

theorem Radial.lower_error {P : Profile} {y E E' G Y k : ℝ}
    (h : Radial P y E G Y k) (he : E'≤E) : Radial P y E' G Y k := by
  obtain ⟨f,g,U,W,Z,B,hf,hg,hz,hu,hw,hb,hh⟩ := h
  refine ⟨f,g,U,W,Z,B,hf,hg,hz,hu,hw,hb,?_⟩
  linarith only [he,hh]

end Strichartz.ArcBounds
namespace Strichartz.Free
open Gauss Stability.SixProbe Stability.SixProbe.RadialWitness ArcBounds

/-- All entries are ordinary real numbers and finite scalar formulas. No
physical arc estimate or desired radial rectangle is a field of this certificate. -/
structure ScalarBoxWitness (t x : ℝ) where
  c : TwoArcs.Data
  L : ArcBounds.Profile
  P : ArcBounds.Profile
  x₀ : ℝ
  z : ℝ
  ηL : ℝ
  ηP : ℝ
  k : ℝ
  t₁ : ℝ
  y : ℝ
  EL : ℝ
  EP : ℝ
  admissible : c.Admissible t
  row : Decomposition.CoefficientsMatch c Center.Coefficients.secondRow ∨
    Decomposition.CoefficientsMatch c Center.Coefficients.thirdRow
  c₁_nonneg : 0≤c.c₁
  c₃_nonneg : 0≤c.c₃
  c₄_nonneg : 0≤c.c₄
  q₀_pos : 0<c.q₀
  q_order : c.q₀≤c.q₁
  x₀_nonneg : 0≤x₀
  x₀_le : x₀≤x
  z_nonneg : 0≤z
  z_le : z≤1
  ηL_nonneg : 0≤ηL
  ηP_nonneg : 0≤ηP
  k_nonneg : 0≤k
  t_le : t≤t₁
  t₁_lt : t₁<1
  y_pos : 0<y
  y_cube : y^3=Schmidt.w t
  line_C : L.C≤TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2)*(6*c.c₃*ηL^5+10*c.c₄*ηL^9)*
    (tableAngle x₀/π)+k*√(√(1-(lineParameter x z)^2))
  line_N : RadialScalar30.lineUpper (TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2))
    (c.c₃*ηL^5) (c.c₄*ηL^9) (π-tableAngle x₀) k (lineParameter x z)≤L.N^2
  plane_C : P.C≤4*(TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)*ηP^3)*tableAngle x₀/π+k*√(1-(-z*x)^2)
  plane_N : RadialScalar30.planeUpper (TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)*ηP^3)
    (tableAngle x₀) k (-z*x)≤P.N^2
  line_E : EL≤-(TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2))*(5*c.c₃*ηL^6+9*c.c₄*ηL^10)*(tableAngle x₀/π)
  plane_E : EP≤-3*(TwoArcs.α*2*c.c₁*(c.q₁-c.q₀))*ηP^4*tableAngle x₀/π
  zero_checks : Checks t (intercept L P t₁ (c.base t y) (c.amp t) (k*sumLimit t₁-EL-EP))
    (planarCoeff P t₁ (c.plane t) (c.amp t)) (c.mixed t)
  edge_checks : Checks t (intercept L P t₁ (c.base t y) (c.amp t) (k*sumLimit t₁-EL-EP)-
    lineCoeff L (c.sixth t) (c.tenth t) (c.amp t)*(104/1000))
    (planarCoeff P t₁ (c.plane t) (c.amp t)) (c.mixed t)

namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)

theorem radialRectangle_of_scalar {g : PlaneH} {p : LineH} {r s x : ℝ} {CP CL : ℂ}
    (hg : d.BestPlane (r:ℂ) g) (hp : d.BestLine (s:ℂ) p)
    (heP : ∀ᵐ a ∂volume,g a=CP*Complex.exp (-(r:ℂ)*(↑‖a‖:ℂ)^2/2))
    (heL : ∀ᵐ a : ℝ ∂volume,p a=CL*Complex.exp (-(s:ℂ)*(a:ℂ)^2/2))
    (hcoord : r=ratioWidth s x) (hx : 0≤x) (hx1 : x<1)
    (w : ScalarBoxWitness d.t x) : d.RadialRectangle g (d.miss p) := by
  obtain ⟨L,P,v,q,EL,EP,hv,hq,_,hL,hP,hLC,hLN,hLb,hPC,hPN,hPb,hEL,hEP⟩ :=
    d.physical_radial_pair_box (βL:=w.L.b) (βP:=w.P.b) hg hp heP heL hcoord
      w.x₀_nonneg w.x₀_le hx1 w.z_nonneg w.z_le w.ηL_nonneg w.ηP_nonneg
      w.k_nonneg w.L.b_pos w.P.b_pos w.c₁_nonneg w.c₃_nonneg w.c₄_nonneg w.q₀_pos w.q_order
  have hA : 0≤TwoArcs.α*(w.c.q₀⁻¹^2-w.c.q₁⁻¹^2) := by
    have hqinv := inv_anti₀ w.q₀_pos w.q_order
    have hs := pow_le_pow_left₀ (inv_nonneg.mpr (w.q₀_pos.trans_le w.q_order).le) hqinv 2
    exact mul_nonneg (by norm_num [TwoArcs.α]) (sub_nonneg.mpr hs)
  have hAP : 0≤TwoArcs.α*2*w.c.c₁*(w.c.q₁-w.c.q₀)*w.ηP^3 := by
    have hqsub := sub_nonneg.mpr w.q_order
    have h₁ := w.c₁_nonneg
    have hη := w.ηP_nonneg
    unfold TwoArcs.α
    positivity
  have hLN' : L.N≤w.L.N := by
    apply (sq_le_sq₀ L.N_nonneg w.L.N_nonneg).mp
    rw [hLN]
    exact (RadialScalar30.line_norm_sq_le hA
      (mul_nonneg w.c₃_nonneg (pow_nonneg w.ηL_nonneg _))
      (mul_nonneg w.c₄_nonneg (pow_nonneg w.ηL_nonneg _)) w.k_nonneg
      (by rw [abs_of_nonneg (line_parameter_range hx hx1 w.z_nonneg w.z_le).1]; exact (line_parameter_range hx hx1 w.z_nonneg w.z_le).2) _).trans w.line_N
  have hPN' : P.N≤w.P.N := by
    apply (sq_le_sq₀ P.N_nonneg w.P.N_nonneg).mp
    rw [hPN]
    exact (RadialScalar30.plane_norm_sq_le hAP w.k_nonneg
      (by rw [neg_mul,abs_neg,abs_of_nonneg (plane_parameter_range hx hx1 w.z_nonneg w.z_le).1]; exact (plane_parameter_range hx hx1 w.z_nonneg w.z_le).2) _).trans w.plane_N
  have hL' := (hL.enlarge (hLC ▸ w.line_C) hLN' le_rfl).lower_error (hEL ▸ w.line_E)
  have hP' := (hP.enlarge (hPC ▸ w.plane_C) hPN' le_rfl).lower_error (hEP ▸ w.plane_E)
  exact ⟨w.c,Ioc (-geometricCutoff s x) (geometricCutoff s x),w.L,w.P,
    (testWidth s x w.z:ℂ),q,v,w.t₁,w.y,w.k,w.EL,w.EP,w.admissible,measurableSet_Ioc,
    w.row,w.q₀_pos,w.q_order,hq,hv,w.t_le,w.t₁_lt,w.y_pos,w.y_cube,w.k_nonneg,
    hL',hP',w.zero_checks,w.edge_checks⟩

end Decomposition
namespace Gauss

/-- Uniform scalar witnesses are sufficient for the remaining normalized task. -/
def ScalarBoxCertificates :=
  ∀ (t x : ℝ),59/200<t → t<281/500 → 0≤x → x<1 → Nonempty (ScalarBoxWitness t x)

theorem pureOrdered_of_scalar (h : ScalarBoxCertificates) : PureOrderedRadialBounds := by
  intro F ι hi hn d r s g p hg hp hG hP hs hsr htl htu _
  obtain ⟨x,hx,hx1,hcoord⟩ := ordered_width_parameter hs hsr
  obtain ⟨CP,_,heP⟩ := hG
  obtain ⟨CL,_,heL⟩ := hP
  have heL' : ∀ᵐ a : ℝ ∂volume,p a=CL*Complex.exp (-(s:ℂ)*(a:ℂ)^2/2) := by
    filter_upwards [heL] with a ha
    have he : (↑‖a‖:ℂ)^2=(a:ℂ)^2 := by exact_mod_cast (show ‖a‖^2=a^2 by rw [Real.norm_eq_abs,sq_abs])
    simpa only [he] using ha
  obtain ⟨w⟩ := h d.t x htl htu hx hx1
  exact d.radialRectangle_of_scalar hg hp heP heL' hcoord hx hx1 w

end Gauss
end Strichartz.Free
