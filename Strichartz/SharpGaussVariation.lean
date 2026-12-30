module

public import Strichartz.SharpGaussLevel
import all Strichartz.SharpGaussLevel
public import Strichartz.SharpGaussTangentTilt
import all Strichartz.SharpGaussTangentTilt

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A comparison with every unnormalized Gaussian
Applying the comparison to opposite exponential perturbations eliminates
the linear term before differentiation.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
variable {f g v : H} {c s : ℝ}

theorem Closest.maximal (a : Closest f g c s) (h : H) (hh : Gaussian h) :
    ‖⟪f,h⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖ :=
  le_of_mul_le_mul_left ((a.max h hh).trans_eq a.norm_ip.symm) a.pos

theorem Closest.variation (a : Closest f g c s) (hv : ExponentialGaussian v) :
    2 * (⟪c • f - g,v - g⟫_ℂ).re ≤ ‖v-g‖^2 := by
  have hm := maximal_exponential a.maximal hv
  have hn : c * ‖⟪f,v⟫_ℂ‖ ≤ ‖v‖ := by
    apply (sq_le_sq₀ (mul_nonneg a.pos.le (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left hm (sq_nonneg c)).trans
    rw [← mul_assoc,← mul_pow,a.norm_ip,one_pow,one_mul]
  have hi : (⟪c • f,v⟫_ℂ).re ≤ ‖v‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [show c • f = (c:ℂ) • f from (Complex.coe_smul c f).symm,inner_smul_left,norm_mul,RCLike.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg a.pos.le]
    exact hn
  have hz : ⟪c • f,g⟫_ℂ = 1 := by
    rw [show c • f = (c:ℂ) • f from (Complex.coe_smul c f).symm,inner_smul_left]
    simpa using a.ip
  have hh : ⟪g,g⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K,a.gauss.unit]
  have ht := @norm_sub_sq ℂ H _ _ _ v g
  change ‖v - g‖^2 = ‖v‖^2 - 2*(⟪v,g⟫_ℂ).re + ‖g‖^2 at ht
  have hsym : (⟪v,g⟫_ℂ).re = (⟪g,v⟫_ℂ).re := by
    rw [← inner_conj_symm]
    rfl
  rw [inner_sub_right,inner_sub_left,inner_sub_left,hz,hh,sub_self,sub_zero,Complex.sub_re,
    ht,hsym,a.gauss.unit]
  linarith only [hi,sq_nonneg (‖v‖-1)]

def res (f g : H) (c : ℝ) := c • f - g

theorem Closest.res_norm (a : Closest f g c s) : ‖res f g c‖^2 = s := by
  have h := Variational.gauss_dist a.gauss.unit a.unit (c := c) (by rw [real_inner_comm]; exact a.real_ip)
  rw [a.scale,add_sub_cancel_left] at h
  exact h

end Strichartz.Free.Gauss
