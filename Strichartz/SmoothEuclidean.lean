module

public import Strichartz.GaussianNorm
import all Strichartz.GaussianNorm
public import Strichartz.SmoothBound
import all Strichartz.SmoothBound

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Two-sided bounds for the actual norm in three dimensions -/
noncomputable section
open MeasureTheory Filter Real
open scoped ENNReal Topology
namespace Strichartz.Free
open Lens Variational SmoothMax

/-- No change of constant for any jointly measurable version of the evolution. -/
theorem spacetime_estimate {g : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (he : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t g)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal ((1/(32*√3))^(1/10:ℝ) * ‖g‖) := by
  rw [eLpNorm_congr_ae (unique_version hu he)]
  change eLpNorm (rep g) q volume ≤ _
  rw [norm_mass (finite g)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [norm_sol,J] using free_estimate g

theorem best_interval : candidate ≤ best ∧
    best ≤ ENNReal.ofReal ((1/(32*√3))^(1/10:ℝ)) ∧
    ENNReal.ofReal ((1/(32*√3))^(1/10:ℝ)) < (1037/1000:ℝ≥0∞)*candidate := by
  refine ⟨best_lower, iSup_le fun f => ?_, ?_⟩
  · have ht := spacetime_estimate (g := f.val) (version _).1 (Eventually.of_forall (version f.val).2)
    rw [f.property,mul_one] at ht
    exact ht
  · have hg := constant_pos
    have hh := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < (1037/1000:ℝ)*constant^(3/10:ℝ))).mpr
      compare_gaussian
    rw [ENNReal.ofReal_mul (by norm_num)] at hh
    unfold candidate
    convert hh using 2
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

namespace Variational

theorem gaussian_le_value : constant ≤ value J := by
  rw [← gaussian_profile.mass_eq]
  exact law.le_value gaussian_profile.unit

theorem coefficient_eventually {f : ℕ → H} (hm : ∀ n, Maximizer J (A n) (f n)) :
    ∀ᶠ n in atTop, 0 < oscValue (A n (f n)) ∧
      1391/2000 < 4*√3*(π*oscValue (A n (f n)))^3 := by
  have hb := above_gaussian (g := gaussian) (le_of_eq gaussian_profile.mass_eq.symm)
  rw [osc_to_free] at hb
  have ht := (limits hm).1
  have he : 1391/2000 < 4*√3*(2*value J)^3 := by
    refine hb.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (by norm_num) (nonneg _)) ?_ _) (by positivity))
    exact mul_le_mul_of_nonneg_left (law.le_value gaussian_profile.unit) (by norm_num)
  have hc := ((ht.const_mul 2).pow 3).const_mul (4*√3)
  filter_upwards [ht.eventually (lt_mem_nhds law.value_pos),
    hc.eventually (lt_mem_nhds he)] with n hn hg
  rw [osc_to_free]
  exact ⟨mul_pos Free.den_pos (div_pos hn constant_pos),hg⟩

end Variational
end Strichartz.Free
