module

public import Strichartz.RadialCovariance30Base
import all Strichartz.RadialCovariance30Base
public import Strichartz.BasisLineGram
import all Strichartz.BasisLineGram

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Totality and exact chirp action for the physical coherent packets. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.RadialCovariance
open Gauss.Line.Fock Gauss.Line.Fock.Basis

theorem chirp_width_pos {a : ℂ} (ha : 0<a.re) (κ : ℝ) :
    0<(a-Complex.I*κ).re := by simpa using ha

theorem chirp_packet {a : ℂ} (ha : 0<a.re) (κ : ℝ) (z : ℂ) :
    chirp κ (Gauss.Line.Fock.packet ha z)=Gauss.Line.Fock.packet (chirp_width_pos ha κ) z := by
  apply Lp.ext
  filter_upwards [chirp_ae κ (Gauss.Line.Fock.packet ha z),packet_ae ha z,
    packet_ae (chirp_width_pos ha κ) z] with x h₁ h₂ h₃
  change chirpVector κ (Gauss.Line.Fock.packet ha z) x=_
  rw [h₁,h₂,h₃,chirpPhase,Gauss.Line.Fock.kernel,Gauss.Line.Fock.kernel,← Complex.exp_add,Real.norm_eq_abs,sq_abs]
  have hs : scale (a-Complex.I*κ)=scale a := by simp [scale]
  rw [hs]
  congr 1
  push_cast
  ring

theorem packet_clm_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S T : LineH →L[ℂ] F) {a : ℂ} (ha : 0<a.re)
    (he : ∀ z, S (Gauss.Line.Fock.packet ha z)=T (Gauss.Line.Fock.packet ha z)) : S=T := by
  let L := S-T
  haveI hc : IsClosed ((L.toLinearMap.ker : Submodule ℂ LineH) : Set LineH) := L.isClosed_ker
  letI : CompleteSpace (L.toLinearMap.ker : Submodule ℂ LineH) := IsClosed.completeSpace_coe
  have hk : L.toLinearMap.ker=⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff,Submodule.eq_bot_iff]
    intro v hv
    apply total ha v
    intro z
    apply Submodule.inner_left_of_mem_orthogonal (K := L.toLinearMap.ker) _ hv
    change L (gen ha z)=0
    simp [gen,L,he z]
  have hz : L.toLinearMap=0 := LinearMap.ker_eq_top.mp hk
  ext f
  have hh := congrArg (fun u : LineH →ₗ[ℂ] F => u f) hz
  exact sub_eq_zero.mp hh

end Strichartz.Free.RadialCovariance
