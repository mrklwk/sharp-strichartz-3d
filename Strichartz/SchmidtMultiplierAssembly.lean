module

public import Strichartz.MultiplierSeriesAssembly
import all Strichartz.MultiplierSeriesAssembly
public import Strichartz.RemainderMultiplier
import all Strichartz.RemainderMultiplier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The spatial multiplier for the actual, possibly infinite, Schmidt
expansion, after subtracting a Gaussian leading product. -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free
open Lens ProductL2 Gauss.Line.Fock Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace
set_option maxHeartbeats 1800000

theorem separated_smul_right (p : PlaneH) (v : LineH) (z : ℂ) :
    separatedInput p (z • v)=z • separatedInput p v := by
  change joinL2 ((tensorMap volume volume) p (z • v))=z • joinL2 ((tensorMap volume volume) p v)
  rw [map_smul,map_smul]

namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} (ha : 0 < a.re) (c : ℂ)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

def schmidtMultiplier : ℝ :=
  ∑' i : Unit ⊕ ι,d.a i^2*(∫ t : ℝ,multiplierEnergy ha c (groundRest ha c (d.v i)) t)

theorem schmidt_multiplier_sum :
    HasSum (fun i : Unit ⊕ ι => d.a i^2*
      (∫ t : ℝ,multiplierEnergy ha c (groundRest ha c (d.v i)) t)) (d.schmidtMultiplier ha c) := by
  apply Summable.hasSum
  apply (d.mass.mul_right (271/1000:ℝ)).summable.of_nonneg_of_le
  · intro i
    exact mul_nonneg (sq_nonneg _) (integral_nonneg (multiplier_energy_nonneg ha c _))
  · intro i
    have h := ground_rest_multiplier ha c (d.v i)
    rw [d.line.norm_eq_one,one_pow] at h
    have h' : (∫ t : ℝ,multiplierEnergy ha c (groundRest ha c (d.v i)) t) ≤ 271/1000 := by
      nlinarith only [h,sq_nonneg ‖⟪unitPacket ha c,d.v i⟫_ℂ‖,
        sq_nonneg ‖hermiteSelect ha c highModes (d.v i)‖]
    exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

theorem schmidt_multiplier_assembly (k z : ℂ) :
    let G := unitPacket ha c
    let β := planeCoefficient G (k • F)-z • d.g o₁
    Gauss.Signed.cost (separatedInput (d.g o₁) G) (k • F-z • separatedInput (d.g o₁) G) ≤
      constant*(A*‖planarProjectionMap (d.g o₁) β‖^2+B*‖β‖^2+
        E*(‖k‖^2*d.planeAvg o₁-
          ‖planarProjectionMap (d.g o₁) (planeCoefficient G (k • F))‖^2)+
        ‖k‖^2*d.schmidtMultiplier ha c) := by
  classical
  let G := unitPacket ha c
  let coeff := fun i : Unit ⊕ ι => k*(d.a i:ℂ)
  let b := fun i : Unit ⊕ ι => coeff i*⟪G,d.v i⟫_ℂ-if i=o₁ then z else 0
  let β := planeCoefficient G (k • F)-z • d.g o₁
  have hf : HasSum (fun i => separatedInput (d.g i) (coeff i • d.v i)) (k • F) := by
    simpa only [separated_smul_right,coeff,smul_smul] using d.series.const_smul k
  have hγ : HasSum (fun i => (coeff i*⟪G,d.v i⟫_ℂ) • d.g i) (planeCoefficient G (k • F)) := by
    have h := (planeCoefficient G).hasSum hf
    refine h.congr_fun fun i => ?_
    rw [planeCoefficient_factor,inner_smul_right]
  have hβ : HasSum (fun i => b i • d.g i) β := by
    have h := hγ.sub (hasSum_ite_eq o₁ (z • d.g o₁))
    refine h.congr_fun fun i => ?_
    simp only [b,sub_smul]
    by_cases hi : i=o₁ <;> simp [hi]
  have hn (i : Unit ⊕ ι) : ‖coeff i‖^2=‖k‖^2*d.a i^2 := by
    simp only [coeff,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hH : HasSum (fun i => ‖coeff i‖^2*‖planarProjectionMap (d.g o₁) (d.g i)‖^2)
      (‖k‖^2*d.planeAvg o₁) := by
    have h := (d.planeAvg_sum o₁).mul_left (‖k‖^2)
    refine h.congr_fun fun i => ?_
    rw [hn]
    have he : d.X o₁ i=‖planarProjectionMap (d.g o₁) (d.g i)‖^2 := (plane_projection _ _).2
    rw [he]
    ring
  have hM : HasSum (fun i => ‖coeff i‖^2*
      (∫ t : ℝ,multiplierEnergy ha c (groundRest ha c (d.v i)) t))
        (‖k‖^2*d.schmidtMultiplier ha c) := by
    have h := (d.schmidt_multiplier_sum ha c).mul_left (‖k‖^2)
    refine h.congr_fun fun i => ?_
    rw [hn]
    ring
  have h := multiplier_series_assembly ha c (d.g o₁) d.g d.plane d.v d.line b coeff hf hβ hH hM
  have he : k • F+separatedInput (β-planeCoefficient G (k • F)) G=
      k • F-z • separatedInput (d.g o₁) G := by
    have hβ : β-planeCoefficient G (k • F)=(-z) • d.g o₁ := by
      unfold β
      rw [neg_smul]
      abel
    rw [hβ]
    change k • F+planeEmbedding G ((-z) • d.g o₁)=_
    rw [map_smul,planeEmbedding_apply,neg_smul,← sub_eq_add_neg]
  change Gauss.Signed.cost (separatedInput (d.g o₁) G)
    (k • F+separatedInput (β-planeCoefficient G (k • F)) G) ≤ _ at h
  rw [he] at h
  exact h

end Decomposition
end Strichartz.Free
