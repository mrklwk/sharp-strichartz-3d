module

public import Strichartz.MultiplierPhase
import all Strichartz.MultiplierPhase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The complete Schmidt energy bound, including a Gaussian leading line. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Decomposition
open Gauss Gauss.Line.Fock Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace
set_option maxHeartbeats 1400000
variable {F : H} {ι : Type} [Nonempty ι] [Countable ι] (d : Decomposition F ι)
  {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem best_line_schmidt_energy (hp : d.BestLine a p) :
    ∃ c phase : ℂ, ‖phase‖=1 ∧ p=phase • unitPacket hp.1.2.1 c ∧
      d.schmidtMultiplier hp.1.2.1 c ≤
        d.first^2*(Schmidt.Replace.H*d.miss p)+d.tail^2*(
          Schmidt.Replace.F*(1-‖planeCoefficient p d.R‖^2)-
          (Schmidt.Replace.F-Schmidt.Replace.H)*(1-d.miss p)*
            ‖planeCoefficient p d.R‖^2/d.miss p) := by
  by_cases hu : 0<d.miss p
  · obtain ⟨c,z,hz,he,hM⟩ := d.best_line_schmidt_multiplier hp hu
    have hn : ‖planeCoefficient (unitPacket hp.1.2.1 c) d.R‖=‖planeCoefficient p d.R‖ := by
      rw [planeCoefficient_phase _ hz,← he,norm_smul,hz,one_mul]
    rw [hn] at hM
    refine ⟨c,z,hz,he,?_⟩
    norm_num only [Schmidt.Replace.F,Schmidt.Replace.H] at *
    exact hM
  have hu₀ : d.miss p=0 := le_antisymm (not_lt.mp hu) (d.miss_nonneg hp.1)
  obtain ⟨c,z,hz,he,hv,hw,hh⟩ := d.best_line_hermite hp
  have hcoef : planeCoefficient p d.R=0 := d.remainder_coefficient_zero p hp.1.1 (by
    unfold miss at hu₀
    linarith)
  have hwzero : d.lineRemainder p=0 := by
    apply norm_eq_zero.mp
    exact sq_eq_zero_iff.mp ((d.line_remainder_sq hp).trans hu₀)
  have hrest : groundRest hp.1.2.1 c (d.v o₁)=0 := by
    rw [hwzero,add_zero] at hv
    calc
      _ = groundRest hp.1.2.1 c (((d.lineHit p:ℂ)*z) • unitPacket hp.1.2.1 c) :=
        congrArg (groundRest hp.1.2.1 c) hv
      _ = 0 := by simp [groundRest,inner_smul_right,inner_self_eq_norm_sq_to_K,ground_packet_norm]
  have hbound : d.remainderMultiplier hp.1.2.1 c ≤ 271/1000 := by
    have hb := d.remainder_multiplier_refined hp.1.2.1 c
    have hhigh : 0≤d.remainderHighMass hp.1.2.1 c := by
      unfold remainderHighMass
      exact tsum_nonneg fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith only [hb,hhigh,sq_nonneg ‖planeCoefficient (unitPacket hp.1.2.1 c) d.R‖]
  refine ⟨c,z,hz,he,?_⟩
  rw [d.schmidt_multiplier_split,hrest]
  have hzenergy : (∫ t : ℝ,multiplierEnergy hp.1.2.1 c (0:LineH) t)=0 := by
    have h := multiplier_energy_smul hp.1.2.1 c (0:ℂ) (0:LineH)
    simpa using congrArg (fun f : ℝ → ℝ => ∫ t,f t) (funext h)
  rw [hzenergy,hu₀,hcoef]
  simpa [Schmidt.Replace.F,Schmidt.Replace.H] using
    mul_le_mul_of_nonneg_left hbound (sq_nonneg d.tail)

theorem normalized_schmidt_energy (hp : d.BestLine a p) :
    ∃ c phase : ℂ, ‖phase‖=1 ∧ p=phase • unitPacket hp.1.2.1 c ∧
      d.mag p^2*d.schmidtMultiplier hp.1.2.1 c ≤
        (Schmidt.Replace.H*d.miss p+d.t^2*(
          Schmidt.Replace.F*(1-‖planeCoefficient p d.R‖^2)-
          (Schmidt.Replace.F-Schmidt.Replace.H)*(1-d.miss p)*
            ‖planeCoefficient p d.R‖^2/d.miss p))/d.lineHit p^2 := by
  obtain ⟨c,z,hz,he,hM⟩ := d.best_line_schmidt_energy hp
  refine ⟨c,z,hz,he,?_⟩
  have h := mul_le_mul_of_nonneg_left hM (sq_nonneg (d.mag p))
  convert h using 1
  unfold mag t
  have hh := (d.best_line_pos hp).ne'
  have hf := d.first_pos.ne'
  field_simp

end Strichartz.Free.Decomposition
