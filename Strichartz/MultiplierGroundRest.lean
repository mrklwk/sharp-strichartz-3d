module

public import Strichartz.MultiplierTimeRefined
import all Strichartz.MultiplierTimeRefined

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Remove the Gaussian coefficient before applying the refined multiplier
bound. This leaves all Hermite degrees at least three unchanged. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock Free.Gauss.Line.Fock.Basis GaussianMoments
set_option maxHeartbeats 1000000
variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

def groundRest (f : LineH) : LineH :=
  f-⟪unitPacket ha c,f⟫_ℂ • unitPacket ha c

theorem ground_packet_norm : ‖unitPacket ha c‖=1 := by
  rw [← shifted_zero ha c]
  exact (shifted ha c).orthonormal.norm_eq_one 0

theorem ground_rest_orthogonal (f : LineH) :
    ⟪unitPacket ha c,groundRest ha c f⟫_ℂ=0 := by
  rw [groundRest,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    ground_packet_norm]
  norm_num

theorem ground_rest_norm (f : LineH) :
    ‖groundRest ha c f‖^2=‖f‖^2-‖⟪unitPacket ha c,f⟫_ℂ‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (⟪unitPacket ha c,f⟫_ℂ • unitPacket ha c) (groundRest ha c f)
    (by rw [inner_smul_left,ground_rest_orthogonal,mul_zero])
  have he : ⟪unitPacket ha c,f⟫_ℂ • unitPacket ha c+groundRest ha c f=f := by
    unfold groundRest
    abel
  rw [he,norm_smul,ground_packet_norm,mul_one] at h
  nlinarith only [h]

theorem ground_rest_high (f : LineH) :
    hermiteSelect ha c highModes (groundRest ha c f)=hermiteSelect ha c highModes f := by
  classical
  apply (shifted ha c).repr.injective
  ext n
  simp only [hermite_select_repr]
  by_cases hn : 3 ≤ n
  · have hz : (shifted ha c).repr (unitPacket ha c) n=0 := by
      rw [← shifted_zero ha c]
      simp [HilbertBasis.repr_self,lp.single_apply,show 0≠n by omega]
    simp only [highModes,Set.indicator,Set.mem_setOf_eq,hn,ite_true,
      groundRest,map_sub,map_smul,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,
      hz,smul_zero,sub_zero]
  · simp [highModes,Set.indicator,hn]

theorem multiplier_energy_nonneg (f : LineH) (t : ℝ) : 0 ≤ multiplierEnergy ha c f t := by
  unfold multiplierEnergy
  apply add_nonneg
  · apply mul_nonneg (Free.Gauss.OscTime.μ_pos ha t).le
    apply integral_nonneg
    intro x
    apply mul_nonneg _ (sq_nonneg _)
    exact (by norm_num : (0:ℝ) ≤ 1/500).trans
      (even_positive (coordinate_pos _).le (coordinate_le_one _))
  · apply mul_nonneg (Free.Gauss.OscTime.μ_pos ha t).le
    apply integral_nonneg
    intro x
    apply mul_nonneg _ (sq_nonneg _)
    unfold oddMultiplier
    have hk := kappa_pos
    have hv := coordinate_pos (nu a t*(x-center a c t))
    positivity

theorem ground_rest_multiplier (f : LineH) :
    (∫ t : ℝ, multiplierEnergy ha c (groundRest ha c f) t) ≤
      (271/1000:ℝ)*(‖f‖^2-‖⟪unitPacket ha c,f⟫_ℂ‖^2)-
        (7/100:ℝ)*‖hermiteSelect ha c highModes f‖^2 := by
  simpa only [ground_rest_norm,ground_rest_high] using
    multiplier_time_refined ha c (groundRest ha c f) (ground_rest_orthogonal ha c f)

end Strichartz.Schmidt.Replace
