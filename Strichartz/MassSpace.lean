module

public import Strichartz.LinearVersion
import all Strichartz.LinearVersion
public import Strichartz.FiniteBound
import all Strichartz.FiniteBound

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Continuity of the free spacetime functional on the whole input space -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Strichartz.Free
open Lens
namespace Variational

def J (f : H) := mass volume (U f)
theorem nonneg (f : H) : 0 ≤ J f := integral_nonneg (fun _ => by positivity)

theorem finite (f : H) : Integrable (fun z => density (U f z)) := by
  obtain ⟨_,h⟩ := nonsharp
  exact (h f).1

local notation "q₀" => ENNReal.ofReal (10/3:ℝ)
local instance : Fact (1 ≤ q₀) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩

theorem mem (f : H) : MemLp (U f) q₀ volume := by
  rw [← integrable_norm_rpow_iff (measurable_U f).aestronglyMeasurable
    (by positivity) (by finiteness), ENNReal.toReal_ofReal (by norm_num)]
  exact finite f

def sol (f : H) : Lp ℂ q₀ (volume : Measure (ℝ × Lens.Space)) := (mem f).toLp _

theorem norm_sol (f : H) : ‖sol f‖ = J f ^ (3/10:ℝ) := by
  rw [sol, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity)
    (by finiteness) (measurable_U f).aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num), show (1:ℝ)/(10/3) = 3/10 by norm_num,
    ← ENNReal.toReal_rpow]
  simp only [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
    (by norm_num : (0:ℝ) ≤ 10/3)]
  unfold J mass
  erw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => by unfold density; positivity))
    (finite f).aestronglyMeasurable]
  rfl

theorem sol_sub (f g : H) : sol (f - g) = sol f - sol g := by
  have h := linear_U 1 (-1) f g
  simp only [one_smul,neg_smul,← sub_eq_add_neg] at h
  apply Lp.ext
  filter_upwards [(mem (f-g)).coeFn_toLp,(mem f).coeFn_toLp,(mem g).coeFn_toLp,
    Lp.coeFn_sub (sol f) (sol g),h] with z hz hf hg hs hu
  exact hz.trans (hu.trans ((congrArg₂ (· - ·) hf.symm hg.symm).trans hs.symm))

theorem continuous_sol : Continuous sol := by
  obtain ⟨C,hC,hu⟩ := finite_bound
  let K : ℝ≥0 := ⟨C ^ (3/10:ℝ), by positivity⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) ?_).continuous
  intro f g
  rw [dist_eq_norm,← sol_sub,norm_sol,dist_eq_norm]
  refine le_trans (Real.rpow_le_rpow (nonneg _) (hu _).2 (by norm_num)) ?_
  rw [Real.mul_rpow hC.le (by positivity),← Real.rpow_mul (norm_nonneg _),
    show (10/3:ℝ)*(3/10) = 1 by norm_num,Real.rpow_one]
  exact le_rfl

theorem norm_power (f : H) : ‖sol f‖ ^ (10/3:ℝ) = J f := by
  rw [norm_sol,← Real.rpow_mul (nonneg _),show (3/10:ℝ)*(10/3) = 1 by norm_num,Real.rpow_one]

theorem continuous_J : Continuous J := by
  simp_rw [show J = fun f => ‖sol f‖ ^ (10/3:ℝ) from funext fun f => (norm_power f).symm]
  exact continuous_sol.norm.rpow_const fun _ => Or.inr (by norm_num)

end Variational
end Strichartz.Free
