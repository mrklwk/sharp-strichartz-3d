module

public import Strichartz.FiniteMultiplierGround
import all Strichartz.FiniteMultiplierGround
public import Strichartz.MultiplierHomogeneity
import all Strichartz.MultiplierHomogeneity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The assembled multiplier for an infinite Schmidt expansion.
All limits concern actual L² vectors and convergent scalar series. -/
noncomputable section
open MeasureTheory Real Polynomial Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free
open Lens ProductL2 Gauss.Line.Fock Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace
set_option maxHeartbeats 1600000

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

theorem separated_ground_rest (p : PlaneH) (v : LineH) (b coeff : ℂ) :
    separatedInput p (b • unitPacket ha c+coeff • groundRest ha c v)=
      separatedInput p (coeff • v)+
        planeEmbedding (unitPacket ha c) ((b-coeff*⟪unitPacket ha c,v⟫_ℂ) • p) := by
  rw [map_smul,planeEmbedding_apply]
  change joinL2 ((tensorMap volume volume) p (b • unitPacket ha c+coeff • groundRest ha c v))=
    joinL2 ((tensorMap volume volume) p (coeff • v))+
      (b-coeff*⟪unitPacket ha c,v⟫_ℂ) • joinL2 ((tensorMap volume volume) p (unitPacket ha c))
  simp only [groundRest,smul_sub,smul_smul,map_add,map_sub,map_smul,
    sub_smul]
  abel

theorem finite_multiplier_gram {ι : Type} (S : Finset ι) (g : PlaneH)
    (p : ι → PlaneH) (hp : Orthonormal ℂ p) (v : ι → LineH) (hv : Orthonormal ℂ v)
    (b coeff : ι → ℂ) :
    Gauss.Signed.cost (separatedInput g (unitPacket ha c))
      (finiteInput S p (fun i => b i • unitPacket ha c+coeff i • groundRest ha c (v i))) ≤
      constant*(A*‖planarProjectionMap g (∑ i ∈ S,b i • p i)‖^2+
        B*(∑ i ∈ S,‖b i‖^2)+E*((∑ i ∈ S,‖coeff i‖^2*‖planarProjectionMap g (p i)‖^2)-
          ‖planarProjectionMap g (∑ i ∈ S,(coeff i*⟪unitPacket ha c,v i⟫_ℂ) • p i)‖^2)+
        ∑ i ∈ S,‖coeff i‖^2*(∫ t : ℝ,multiplierEnergy ha c (groundRest ha c (v i)) t)) := by
  have h := finite_multiplier_cost ha c S g p hp b (fun i => coeff i • groundRest ha c (v i))
    (fun i _ => by rw [inner_smul_right,ground_rest_orthogonal,mul_zero])
  rw [finite_scalar_weighted,weighted_ground_rest ha c S g p v hv coeff] at h
  simp_rw [multiplier_energy_smul,integral_const_mul] at h
  exact h

theorem multiplier_series_assembly {ι : Type} (g : PlaneH)
    (p : ι → PlaneH) (hp : Orthonormal ℂ p) (v : ι → LineH) (hv : Orthonormal ℂ v)
    (b coeff : ι → ℂ) {f : H} {β : PlaneH} {H₀ M : ℝ}
    (hf : HasSum (fun i => separatedInput (p i) (coeff i • v i)) f)
    (hβ : HasSum (fun i => b i • p i) β)
    (hH : HasSum (fun i => ‖coeff i‖^2*‖planarProjectionMap g (p i)‖^2) H₀)
    (hM : HasSum (fun i => ‖coeff i‖^2*
      (∫ t : ℝ,multiplierEnergy ha c (groundRest ha c (v i)) t)) M) :
    Gauss.Signed.cost (separatedInput g (unitPacket ha c))
      (f+separatedInput (β-planeCoefficient (unitPacket ha c) f) (unitPacket ha c)) ≤
      constant*(A*‖planarProjectionMap g β‖^2+B*‖β‖^2+
        E*(H₀-‖planarProjectionMap g (planeCoefficient (unitPacket ha c) f)‖^2)+M) := by
  let G := unitPacket ha c
  have hγ : HasSum (fun i => (coeff i*⟪G,v i⟫_ℂ) • p i) (planeCoefficient G f) := by
    have h := (planeCoefficient G).hasSum hf
    refine h.congr_fun fun i => ?_
    rw [planeCoefficient_factor,inner_smul_right]
  have hs := hf.add ((planeEmbedding G).hasSum (hβ.sub hγ))
  have hs' : HasSum
      (fun i => separatedInput (p i) (b i • G+coeff i • groundRest ha c (v i)))
      (f+separatedInput (β-planeCoefficient G f) G) := by
    refine hs.congr_fun fun i => ?_
    rw [separated_ground_rest ha c]
    congr 1
    rw [sub_smul]
  have hn := Strichartz.Space.orthogonal_energy hp hβ
  have hPβ := ((planarProjectionMap g).continuous.tendsto β).comp hβ
  have hPγ := ((planarProjectionMap g).continuous.tendsto (planeCoefficient G f)).comp hγ
  change Tendsto (fun S : Finset ι => ∑ i ∈ S,‖coeff i‖^2*‖planarProjectionMap g (p i)‖^2)
    atTop (𝓝 H₀) at hH
  change Tendsto (fun S : Finset ι => ∑ i ∈ S,‖b i‖^2) atTop (𝓝 (‖β‖^2)) at hn
  change Tendsto (fun S : Finset ι => ∑ i ∈ S,‖coeff i‖^2*
    (∫ t : ℝ,multiplierEnergy ha c (groundRest ha c (v i)) t)) atTop (𝓝 M) at hM
  have hR := ((hPβ.norm.pow 2).const_mul A |>.add (hn.const_mul B)).add
    ((hH.sub (hPγ.norm.pow 2)).const_mul E) |>.add hM |>.const_mul constant
  have hL := (Gauss.Signed.continuous_cost.tendsto
    (separatedInput g G,f+separatedInput (β-planeCoefficient G f) G)).comp
      (tendsto_const_nhds.prodMk_nhds hs')
  apply le_of_tendsto_of_tendsto' hL hR
  intro S
  exact finite_multiplier_gram ha c S g p hp v hv b coeff

end Strichartz.Free
