module

public import Strichartz.SchmidtCoefficients
import all Strichartz.SchmidtCoefficients
public import Strichartz.HighModeCancellation
import all Strichartz.HighModeCancellation
public import Strichartz.MultiplierGroundRest
import all Strichartz.MultiplierGroundRest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Orthogonality forces high Hermite mass in the actual, possibly
infinite, Schmidt remainder. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Decomposition
open Gauss.Line.Fock Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace
set_option maxHeartbeats 1200000

variable {F : H} {ι : Type} [Nonempty ι] (d : Decomposition F ι)
  {a : ℂ} (ha : 0 < a.re) (c : ℂ)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

omit [Nonempty ι] in
theorem leading_ground_hit (α : ℂ) (w : LineH)
    (hv : d.v o₁=α • unitPacket ha c+w)
    (hw : ∀ n, n<3 → (shifted ha c).repr w n=0) :
    d.lineHit (unitPacket ha c)^2=‖α‖^2 := by
  have hz : ⟪unitPacket ha c,w⟫_ℂ=0 := by
    simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using hw 0 (by omega)
  rw [lineHit,norm_inner_symm,hv,inner_add_right,inner_smul_right,
    inner_self_eq_norm_sq_to_K,ground_packet_norm,hz]
  norm_num

omit [Nonempty ι] in
theorem leading_ground_rest_norm (α : ℂ) (w : LineH)
    (hv : d.v o₁=α • unitPacket ha c+w)
    (hw : ∀ n, n<3 → (shifted ha c).repr w n=0) :
    ‖w‖^2=1-d.lineHit (unitPacket ha c)^2 := by
  have hz : ⟪unitPacket ha c,w⟫_ℂ=0 := by
    simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using hw 0 (by omega)
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • unitPacket ha c) w
    (by rw [inner_smul_left,hz,mul_zero])
  rw [← hv,d.line.norm_eq_one,norm_smul,ground_packet_norm,mul_one] at h
  rw [d.leading_ground_hit ha c α w hv hw]
  nlinarith only [h]

def remainderHighMass : ℝ :=
  ∑' i : ι, d.b i^2*‖hermiteSelect ha c highModes (d.v (.inr i))‖^2

theorem remainder_high_sum :
    HasSum (fun i : ι => d.b i^2*‖hermiteSelect ha c highModes (d.v (.inr i))‖^2)
      (d.remainderHighMass ha c) := by
  apply Summable.hasSum
  apply d.normalized_remainder_mass.summable.of_nonneg_of_le
  · intro i; positivity
  · intro i
    have h := hermite_select_norms ha c highModes (d.v (.inr i))
    rw [d.line.norm_eq_one,one_pow] at h
    have h' : ‖hermiteSelect ha c highModes (d.v (.inr i))‖^2 ≤ 1 := by
      linarith only [h,sq_nonneg ‖hermiteSelect ha c highModesᶜ (d.v (.inr i))‖]
    exact (mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans_eq (mul_one _)

omit [Nonempty ι] in
theorem remainder_high_nonneg : 0 ≤ d.remainderHighMass ha c :=
  tsum_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem remainder_high_le : d.remainderHighMass ha c ≤ 1 := by
  apply hasSum_le _ (d.remainder_high_sum ha c) d.normalized_remainder_mass
  intro i
  have h := hermite_select_norms ha c highModes (d.v (.inr i))
  rw [d.line.norm_eq_one,one_pow] at h
  have h' : ‖hermiteSelect ha c highModes (d.v (.inr i))‖^2 ≤ 1 := by
    linarith only [h,sq_nonneg ‖hermiteSelect ha c highModesᶜ (d.v (.inr i))‖]
  exact (mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans_eq (mul_one _)

theorem remainder_forced_high (α : ℂ) (w : LineH)
    (hv : d.v o₁=α • unitPacket ha c+w)
    (hw : ∀ n, n<3 → (shifted ha c).repr w n=0) :
    ‖α‖^2*‖planeCoefficient (unitPacket ha c) d.R‖^2 ≤
      ‖w‖^2*d.remainderHighMass ha c := by
  apply hasSum_le _ ((d.remainder_coefficient_energy (unitPacket ha c)).mul_left (‖α‖^2))
    ((d.remainder_high_sum ha c).mul_left (‖w‖^2))
  intro i
  have h := forced_high_mass ha c α w (d.v (.inr i)) hw (by
    rw [← hv]
    exact d.line.inner_eq_zero (by simp : o₁≠Sum.inr i))
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (d.b i))
  nlinarith only [h']

end Strichartz.Free.Decomposition
