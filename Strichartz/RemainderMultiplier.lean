module

public import Strichartz.RemainderHighModes
import all Strichartz.RemainderHighModes
public import Strichartz.MultiplierGroundRest
import all Strichartz.MultiplierGroundRest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact multiplier gain after summing every Schmidt coefficient.
The remaining spatial assembly is separate from this infinite-series estimate. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Decomposition
open Gauss.Line.Fock Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace
set_option maxHeartbeats 1200000

variable {F : H} {ι : Type} [Nonempty ι] (d : Decomposition F ι)
  {a : ℂ} (ha : 0 < a.re) (c : ℂ)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

def remainderMultiplier : ℝ :=
  ∑' i : ι, d.b i^2*(∫ t : ℝ, multiplierEnergy ha c (groundRest ha c (d.v (.inr i))) t)

theorem remainder_multiplier_sum :
    HasSum (fun i : ι => d.b i^2*
      (∫ t : ℝ, multiplierEnergy ha c (groundRest ha c (d.v (.inr i))) t))
      (d.remainderMultiplier ha c) := by
  apply Summable.hasSum
  apply (d.normalized_remainder_mass.mul_right (271/1000:ℝ)).summable.of_nonneg_of_le
  · intro i
    exact mul_nonneg (sq_nonneg _) (integral_nonneg (multiplier_energy_nonneg ha c _))
  · intro i
    have h := ground_rest_multiplier ha c (d.v (.inr i))
    rw [d.line.norm_eq_one,one_pow] at h
    have h' : (∫ t : ℝ, multiplierEnergy ha c (groundRest ha c (d.v (.inr i))) t) ≤
        271/1000 := by
      nlinarith only [h,sq_nonneg ‖⟪unitPacket ha c,d.v (.inr i)⟫_ℂ‖,
        sq_nonneg ‖hermiteSelect ha c highModes (d.v (.inr i))‖]
    exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

theorem remainder_multiplier_refined :
    d.remainderMultiplier ha c ≤
      (271/1000:ℝ)*(1-‖planeCoefficient (unitPacket ha c) d.R‖^2)-
        (7/100:ℝ)*d.remainderHighMass ha c := by
  have hR := ((d.normalized_remainder_mass.sub
    (d.remainder_coefficient_energy (unitPacket ha c))).mul_left (271/1000:ℝ)).sub
      ((d.remainder_high_sum ha c).mul_left (7/100:ℝ))
  apply hasSum_le _ (d.remainder_multiplier_sum ha c) hR
  intro i
  have h := mul_le_mul_of_nonneg_left (ground_rest_multiplier ha c (d.v (.inr i)))
    (sq_nonneg (d.b i))
  rw [d.line.norm_eq_one,one_pow] at h
  nlinarith only [h]

theorem remainder_multiplier_forced (α : ℂ) (w : LineH)
    (hv : d.v o₁=α • unitPacket ha c+w)
    (hw : ∀ n, n<3 → (shifted ha c).repr w n=0) (hw' : 0 < ‖w‖^2) :
    d.remainderMultiplier ha c ≤
      (271/1000:ℝ)*(1-‖planeCoefficient (unitPacket ha c) d.R‖^2)-
        (7/100:ℝ)*‖α‖^2*‖planeCoefficient (unitPacket ha c) d.R‖^2/‖w‖^2 := by
  have hf := d.remainder_forced_high ha c α w hv hw
  have hdiv : ‖α‖^2*‖planeCoefficient (unitPacket ha c) d.R‖^2/‖w‖^2 ≤
      d.remainderHighMass ha c := by
    exact (div_le_iff₀ hw').mpr (by simpa only [mul_comm] using hf)
  have h := d.remainder_multiplier_refined ha c
  calc
    _ ≤ _ := h
    _ ≤ (271/1000:ℝ)*(1-‖planeCoefficient (unitPacket ha c) d.R‖^2)-
        (7/100:ℝ)*(‖α‖^2*‖planeCoefficient (unitPacket ha c) d.R‖^2/‖w‖^2) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hdiv (by norm_num : (0:ℝ) ≤ 7/100)) _
    _ = _ := by ring

def remainderMultiplierEnergy (t : ℝ) : ℝ :=
  ∑' i : ι, d.b i^2*multiplierEnergy ha c (groundRest ha c (d.v (.inr i))) t

variable [Countable ι]

theorem remainder_multiplier_integrable :
    Integrable (d.remainderMultiplierEnergy ha c) ∧
      (∫ t : ℝ, d.remainderMultiplierEnergy ha c t)=d.remainderMultiplier ha c := by
  let f := fun (i : ι) (t : ℝ) => d.b i^2*
    multiplierEnergy ha c (groundRest ha c (d.v (.inr i))) t
  have hi (i : ι) : Integrable (f i) :=
    (multiplier_energy_integrable ha c _).const_mul _
  have hn (i : ι) (t : ℝ) : 0 ≤ f i t :=
    mul_nonneg (sq_nonneg _) (multiplier_energy_nonneg ha c _ t)
  have hs : HasSum (fun i : ι => ∫ t : ℝ, f i t) (d.remainderMultiplier ha c) := by
    simpa only [f,integral_const_mul] using d.remainder_multiplier_sum ha c
  obtain ⟨hI,hS⟩ := Strichartz.Space.section_series_integrable hi hn hs.summable
  exact ⟨hI,hS.unique hs⟩

theorem remainder_multiplier_time_bound (α : ℂ) (w : LineH)
    (hv : d.v o₁=α • unitPacket ha c+w)
    (hw : ∀ n, n<3 → (shifted ha c).repr w n=0) (hw' : 0 < ‖w‖^2) :
    (∫ t : ℝ, d.remainderMultiplierEnergy ha c t) ≤
      (271/1000:ℝ)*(1-‖planeCoefficient (unitPacket ha c) d.R‖^2)-
        (7/100:ℝ)*‖α‖^2*‖planeCoefficient (unitPacket ha c) d.R‖^2/‖w‖^2 := by
  rw [(d.remainder_multiplier_integrable ha c).2]
  exact d.remainder_multiplier_forced ha c α w hv hw hw'

theorem remainder_multiplier_time_normalized (α : ℂ) (w : LineH)
    (hv : d.v o₁=α • unitPacket ha c+w)
    (hw : ∀ n, n<3 → (shifted ha c).repr w n=0)
    (hu : 0 < 1-d.lineHit (unitPacket ha c)^2) :
    (∫ t : ℝ, d.remainderMultiplierEnergy ha c t) ≤
      (271/1000:ℝ)*(1-‖planeCoefficient (unitPacket ha c) d.R‖^2)-
        (7/100:ℝ)*d.lineHit (unitPacket ha c)^2*‖planeCoefficient (unitPacket ha c) d.R‖^2/
          (1-d.lineHit (unitPacket ha c)^2) := by
  have h := d.remainder_multiplier_time_bound ha c α w hv hw (by
    rw [d.leading_ground_rest_norm ha c α w hv hw]
    exact hu)
  rwa [← d.leading_ground_hit ha c α w hv hw,d.leading_ground_rest_norm ha c α w hv hw] at h

end Strichartz.Free.Decomposition
