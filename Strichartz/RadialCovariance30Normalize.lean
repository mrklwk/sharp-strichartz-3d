module

public import Strichartz.RadialCovariance30Pure
import all Strichartz.RadialCovariance30Pure
public import Strichartz.CommonWidthOrder30
import all Strichartz.CommonWidthOrder30

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! One common physical word puts two centered Gaussian widths in positive
real order. The optional inversion is itself a chirp/free-time/chirp word. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.RadialCovariance
open Gauss Gauss.Line.Fock.Basis

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def inverseSymmetry : DimFlow.Input E ≃ₗᵢ[ℂ] DimFlow.Input E :=
  (chirp (-1)).trans ((DimFlow.evolve (1/2)).trans (chirp (-1)))

def orientSymmetry (flip : Bool) : DimFlow.Input E ≃ₗᵢ[ℂ] DimFlow.Input E :=
  if flip then inverseSymmetry else LinearIsometryEquiv.refl ℂ _

def normalizer (κ τ : ℝ) (flip : Bool) : DimFlow.Input E ≃ₗᵢ[ℂ] DimFlow.Input E :=
  (chirp κ).trans ((DimFlow.evolve τ).trans (orientSymmetry flip))

private theorem inverse_width_formula (a : ℂ) :
    ((a-Complex.I*(-1:ℝ))/denom (a-Complex.I*(-1:ℝ)) (1/2))-Complex.I*(-1:ℝ)=
      CommonChirp.inverseChain a := by
  simp only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,sub_neg_eq_add,
    CommonChirp.inverseChain,denom]
  norm_num
  congr 2 <;> ring

theorem Pure.lineInverse {a : ℂ} {f : LineH} (hf : Pure a f) (ha : 0<a.re) :
    Pure (CommonChirp.inverseChain a) (inverseSymmetry f) := by
  have h := ((hf.chirp (-1)).lineFlow (chirp_width_pos ha (-1)) (1/2)).chirp (-1)
  rw [inverse_width_formula] at h
  exact h

theorem Pure.planeInverse {a : ℂ} {f : PlaneH} (hf : Pure a f) (ha : 0<a.re) :
    Pure (CommonChirp.inverseChain a) (inverseSymmetry f) := by
  have h := ((hf.chirp (-1)).planeFlow (chirp_width_pos ha (-1)) (1/2)).chirp (-1)
  rw [inverse_width_formula] at h
  exact h

theorem Pure.lineOrient {a : ℂ} {f : LineH} (hf : Pure a f) (ha : 0<a.re) (flip : Bool) :
    Pure (CommonChirp.orient flip a) (orientSymmetry flip f) := by
  cases flip
  · exact hf
  · exact hf.lineInverse ha

theorem Pure.planeOrient {a : ℂ} {f : PlaneH} (hf : Pure a f) (ha : 0<a.re) (flip : Bool) :
    Pure (CommonChirp.orient flip a) (orientSymmetry flip f) := by
  cases flip
  · exact hf
  · exact hf.planeInverse ha

theorem Pure.lineNormalize {a : ℂ} {f : LineH} (hf : Pure a f) (ha : 0<a.re)
    (κ τ : ℝ) (flip : Bool) :
    Pure (CommonChirp.orient flip ((a-Complex.I*κ)/denom (a-Complex.I*κ) τ))
      (normalizer κ τ flip f) :=
  ((hf.chirp κ).lineFlow (chirp_width_pos ha κ) τ).lineOrient
    (Gauss.Line.Fock.Basis.width_pos (chirp_width_pos ha κ) τ) flip

theorem Pure.planeNormalize {a : ℂ} {f : PlaneH} (hf : Pure a f) (ha : 0<a.re)
    (κ τ : ℝ) (flip : Bool) :
    Pure (CommonChirp.orient flip ((a-Complex.I*κ)/denom (a-Complex.I*κ) τ))
      (normalizer κ τ flip f) :=
  ((hf.chirp κ).planeFlow (chirp_width_pos ha κ) τ).planeOrient
    (Gauss.Line.Fock.Basis.width_pos (chirp_width_pos ha κ) τ) flip

theorem inverseSymmetry_tensor (f : PlaneH) (g : LineH) :
    inverseSymmetry (separatedInput f g)=
      separatedInput (inverseSymmetry f) (inverseSymmetry g) := by
  change chirp (-1) (flow (1/2) (chirp (-1) (separatedInput f g)))=_
  rw [chirp_tensor,flow_factor,chirp_tensor]
  rfl

theorem orientSymmetry_tensor (flip : Bool) (f : PlaneH) (g : LineH) :
    orientSymmetry flip (separatedInput f g)=
      separatedInput (orientSymmetry flip f) (orientSymmetry flip g) := by
  cases flip
  · rfl
  · exact inverseSymmetry_tensor f g

theorem normalizer_tensor (κ τ : ℝ) (flip : Bool) (f : PlaneH) (g : LineH) :
    normalizer κ τ flip (separatedInput f g)=
      separatedInput (normalizer κ τ flip f) (normalizer κ τ flip g) := by
  change orientSymmetry flip (flow τ (chirp κ (separatedInput f g)))=_
  rw [chirp_tensor,flow_factor,orientSymmetry_tensor]
  rfl

/-- Both actual Gaussians are put into pure positive real form, with ordered
widths, by independent Weyl displacements and the same subsequent word. -/
theorem normalized_pair {a b : ℂ} {g : PlaneH} {p : LineH}
    (hg : Width a g) (hp : Width b p) :
    ∃ (y q : R3) (κ τ : ℝ) (flip : Bool) (R S : ℝ), 0<S ∧ S≤R ∧
      Pure (R:ℂ) (normalizer κ τ flip (weyl y.ofLp.1 q.ofLp.1 g)) ∧
      Pure (S:ℂ) (normalizer κ τ flip (weyl y.ofLp.2 q.ofLp.2 p)) := by
  obtain ⟨yg,qg,hG⟩ := width_center_pure hg
  obtain ⟨yp,qp,hP⟩ := width_center_pure hp
  obtain ⟨κ,τ,flip,R,S,hS,hSR,hR',hS',_,_⟩ :=
    CommonChirp.common_ordered_real_widths hg.2.1 hp.2.1
  refine ⟨WithLp.toLp 2 (yg,yp),WithLp.toLp 2 (qg,qp),κ,τ,flip,R,S,hS,hSR,?_,?_⟩
  · have h := hG.planeNormalize hg.2.1 κ τ flip
    change Pure (CommonChirp.orient flip ((a-Complex.I*κ)/(1+2*Complex.I*τ*(a-Complex.I*κ)))) _ at h
    simpa only [hR'] using h
  · have h := hP.lineNormalize hp.2.1 κ τ flip
    change Pure (CommonChirp.orient flip ((b-Complex.I*κ)/(1+2*Complex.I*τ*(b-Complex.I*κ)))) _ at h
    simpa only [hS'] using h

end Strichartz.Free.RadialCovariance
