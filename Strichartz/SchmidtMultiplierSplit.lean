module

public import Strichartz.SchmidtMultiplierAssembly
import all Strichartz.SchmidtMultiplierAssembly
public import Strichartz.BestLineMultiplier
import all Strichartz.BestLineMultiplier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The assembled energy splits into the leading line and the normalized
Schmidt remainder. Closest-Gaussian optimality supplies both estimates. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Decomposition
open Gauss Gauss.Line.Fock Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace
set_option maxHeartbeats 1400000

variable {F : H} {ι : Type} [Nonempty ι] (d : Decomposition F ι)
  {a : ℂ} (ha : 0 < a.re) (c : ℂ)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem schmidt_multiplier_split :
    d.schmidtMultiplier ha c=
      d.first^2*(∫ t : ℝ,multiplierEnergy ha c (groundRest ha c (d.v o₁)) t)+
      d.tail^2*d.remainderMultiplier ha c := by
  have ht : HasSum (fun i : ι => d.a (.inr i)^2*
      (∫ t : ℝ,multiplierEnergy ha c (groundRest ha c (d.v (.inr i))) t))
        (d.tail^2*d.remainderMultiplier ha c) := by
    have h := (d.remainder_multiplier_sum ha c).mul_left (d.tail^2)
    refine h.congr_fun fun i => ?_
    unfold b
    rw [div_pow]
    have ht := d.tail_pos.ne'
    field_simp
  apply (d.schmidt_multiplier_sum ha c).unique
  exact HasSum.sum (hasSum_unique _) ht

theorem schmidt_plane_split :
    d.planeAvg o₁=d.first^2*d.headPlane+d.tail^2*d.mixedPlane := by
  have ht : HasSum (fun i : ι => d.a (.inr i)^2*d.X o₁ (.inr i))
      (d.tail^2*d.mixedPlane) := by
    have h := d.normalized_remainder_plane.mul_left (d.tail^2)
    refine h.congr_fun fun i => ?_
    unfold b
    rw [div_pow]
    have ht := d.tail_pos.ne'
    field_simp
  exact (d.planeAvg_sum o₁).unique (HasSum.sum (hasSum_unique _) ht)

variable [Countable ι]

theorem best_line_schmidt_multiplier {p : LineH} (hp : d.BestLine a p) (hu : 0 < d.miss p) :
    ∃ c z : ℂ, ‖z‖=1 ∧ p=z • unitPacket hp.1.2.1 c ∧
      d.schmidtMultiplier hp.1.2.1 c ≤
        d.first^2*((201/1000:ℝ)*d.miss p)+d.tail^2*(
          (271/1000:ℝ)*(1-‖planeCoefficient (unitPacket hp.1.2.1 c) d.R‖^2)-
          (7/100:ℝ)*(1-d.miss p)*‖planeCoefficient (unitPacket hp.1.2.1 c) d.R‖^2/d.miss p) := by
  obtain ⟨c,z,hz,he,hv,hw,hh⟩ := d.best_line_hermite hp
  have hw₀ : ⟪unitPacket hp.1.2.1 c,d.lineRemainder p⟫_ℂ=0 := by
    simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using hw 0 (by decide)
  have hrest : groundRest hp.1.2.1 c (d.v o₁)=d.lineRemainder p := by
    calc
      _ = groundRest hp.1.2.1 c (((d.lineHit p:ℂ)*z) • unitPacket hp.1.2.1 c +
          d.lineRemainder p) := congrArg (groundRest hp.1.2.1 c) hv
      _ = _ := by
        rw [groundRest,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
          ground_packet_norm,hw₀]
        norm_num
  have h₁ := multiplier_time_high_required hp.1.2.1 c (d.lineRemainder p) hw
  rw [d.line_remainder_sq hp] at h₁
  have h₂ := d.remainder_multiplier_time_normalized hp.1.2.1 c
    ((d.lineHit p:ℂ)*z) (d.lineRemainder p) hv hw (by rwa [hh])
  rw [(d.remainder_multiplier_integrable hp.1.2.1 c).2,hh] at h₂
  have h₂' : d.remainderMultiplier hp.1.2.1 c ≤
      (271/1000:ℝ)*(1-‖planeCoefficient (unitPacket hp.1.2.1 c) d.R‖^2)-
        (7/100:ℝ)*(1-d.miss p)*‖planeCoefficient (unitPacket hp.1.2.1 c) d.R‖^2/d.miss p := by
    simpa only [miss,sub_sub_cancel] using h₂
  refine ⟨c,z,hz,he,?_⟩
  rw [d.schmidt_multiplier_split,hrest]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
    (mul_le_mul_of_nonneg_left h₂' (sq_nonneg _))

end Strichartz.Free.Decomposition
