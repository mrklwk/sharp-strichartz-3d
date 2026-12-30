module

public import Strichartz.SharpGaussClose
import all Strichartz.SharpGaussClose
public import Strichartz.SmoothLate
import all Strichartz.SmoothLate

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # From the Gaussian test along compact maxima to the exact free constant -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology ENNReal InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

theorem escape {u : ℕ → H} (hm : ∀ n, Maximizer J (A n) (u n))
    (hk : constant < value J) :
    ∀ᶠ n in atTop, ¬ Witness (u n) := by
  have ht : Tendsto (fun n => value J - J (u n)) atTop (𝓝 0) := by
    simpa using (limits hm).2.2.2.const_sub (value J)
  have hp := law.value_pos
  have h₁ := ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < value J/10^14))
  have h₂ := ht.eventually (gt_mem_nhds (by
    exact div_pos (sub_pos.mpr hk) (by norm_num) : (0:ℝ) < (value J-constant)/180000))
  filter_upwards [h₁,h₂] with n hd he w
  have hc := w.close (hm n).1 (le_of_lt hd)
  change value J-J (u n) < (value J-constant)/180000 at he
  linarith only [he,hc]

theorem exact_of_frequent {u : ℕ → H} (hm : ∀ n, Maximizer J (A n) (u n))
    (hw : ∃ᶠ n in atTop, Witness (u n)) :
    value J = constant :=
  le_antisymm (le_of_not_gt fun hk => hw (escape hm hk)) gaussian_le_value

theorem exact_of_late (hw : ∀ n f, LateMaximum n f → Witness f) :
    value J = constant := by
  choose u hm ho using exists_optimal
  apply exact_of_frequent hm
  exact ((late_maxima hm ho).mono fun n hn => hw n _ hn).frequently

theorem mass_of_exact (he : value J = constant) (f : H) :
    J f ≤ constant * ‖f‖^(10/3:ℝ) := by
  rw [mul_comm,← he]
  exact law.bound f

theorem norm_of_exact (he : value J = constant) (f : H) :
    eLpNorm (rep f) q volume ≤ ENNReal.ofReal (constant^(3/10:ℝ) * ‖f‖) := by
  rw [norm_mass (finite f)]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.rpow_le_rpow (nonneg f) (mass_of_exact he f)
    (by norm_num : (0:ℝ) ≤ 3/10)
  rw [Real.mul_rpow constant_pos.le (by positivity),← Real.rpow_mul (norm_nonneg _),
    show (10/3:ℝ)*(3/10) = 1 by norm_num,Real.rpow_one] at h
  exact h

theorem best_of_exact (he : value J = constant) : best = candidate := by
  refine le_antisymm (iSup_le fun f => ?_) best_lower
  simpa only [candidate,f.property,mul_one] using norm_of_exact he f.val

end Strichartz.Free.Gauss
