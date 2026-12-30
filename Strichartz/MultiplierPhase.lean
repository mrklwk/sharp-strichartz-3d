module

public import Strichartz.SchmidtMultiplierSplit
import all Strichartz.SchmidtMultiplierSplit
public import Strichartz.ReplaceApply
import all Strichartz.ReplaceApply

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Removing the immaterial complex phase from the Gaussian multiplier. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens Gauss.Line.Fock Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace
set_option maxHeartbeats 1600000

theorem planeCoefficient_smul (G : LineH) (z : ℂ) (f : H) :
    planeCoefficient (z • G) f=conj z • planeCoefficient G f := by
  apply ext_inner_left ℂ
  intro p
  rw [planeCoefficient_inner,separated_smul_right,inner_smul_left,inner_smul_right,
    planeCoefficient_inner]

theorem cost_phase (g f : H) {z : ℂ} (hz : ‖z‖=1) :
    Gauss.Signed.cost (z • g) f=Gauss.Signed.cost g f := by
  unfold Gauss.Signed.cost
  apply integral_congr_ae
  filter_upwards [Variational.U_mul z g] with t ht
  rw [ht,norm_mul,hz,one_mul]

theorem planeCoefficient_phase (G : LineH) {z : ℂ} (hz : ‖z‖=1) (f : H) :
    planeCoefficient G f=z • planeCoefficient (z • G) f := by
  rw [planeCoefficient_smul,smul_smul,Complex.mul_conj']
  simp only [hz,Complex.ofReal_one,one_pow,one_smul]

namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} (ha : 0 < a.re) (c : ℂ)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem schmidt_multiplier_phase {p : LineH} {phase : ℂ} (hphase : ‖phase‖=1)
    (hp : p=phase • unitPacket ha c) (k z : ℂ) :
    let β := planeCoefficient p (k • F)-z • d.g o₁
    Gauss.Signed.cost (separatedInput (d.g o₁) p) (k • F-z • separatedInput (d.g o₁) p) ≤
      constant*(A*‖planarProjectionMap (d.g o₁) β‖^2+B*‖β‖^2+
        E*(‖k‖^2*d.planeAvg o₁-
          ‖planarProjectionMap (d.g o₁) (planeCoefficient p (k • F))‖^2)+
        ‖k‖^2*d.schmidtMultiplier ha c) := by
  let G := unitPacket ha c
  have hc : planeCoefficient G (k • F)=phase • planeCoefficient p (k • F) := by
    rw [hp]
    exact planeCoefficient_phase G hphase _
  have he : separatedInput (d.g o₁) p=phase • separatedInput (d.g o₁) G := by
    rw [hp,separated_smul_right]
  have hβ : planeCoefficient G (k • F)-(z*phase) • d.g o₁=
      phase • (planeCoefficient p (k • F)-z • d.g o₁) := by
    rw [hc,smul_sub,smul_smul,mul_comm z phase]
  have h := d.schmidt_multiplier_assembly ha c k (z*phase)
  dsimp only at h ⊢
  change Gauss.Signed.cost (separatedInput (d.g o₁) G) _ ≤ _ at h
  rw [hβ,hc] at h
  simp only [map_smul,norm_smul,hphase,one_mul] at h ⊢
  rw [he,smul_smul,cost_phase _ _ hphase]
  exact h

theorem replace_cost_eq (p : LineH) :
    d.replaceCost p=Gauss.Signed.cost (d.replaced p)
      ((d.mag p:ℂ) • F-((Schmidt.Replace.a*d.mag p^2:ℝ):ℂ) • d.replaced p)/SmoothMax.value Variational.J := by
  unfold replaceCost Strichartz.square Gauss.Signed.cost
  simp only [Complex.coe_smul]
  congr 1
  apply integral_congr_ae
  have h := linear_U (d.mag p) (-(Schmidt.Replace.a*d.mag p^2)) F (d.replaced p)
  simp only [neg_smul,← sub_eq_add_neg] at h
  filter_upwards [h] with t ht
  erw [ht]

end Decomposition
end Strichartz.Free
