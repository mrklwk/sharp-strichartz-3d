module

public import Strichartz.SliceCauchy
import all Strichartz.SliceCauchy
public import Strichartz.SliceUpper
import all Strichartz.SliceUpper
public import Strichartz.SliceFlux
import all Strichartz.SliceFlux
public import Strichartz.LineFockLimits
import all Strichartz.LineFockLimits

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Differential inequalities on a shell, before taking the limit. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model Slice

variable {A : ℂ → ℂ} (h : Admissible A)
include h

theorem low_shell {a r : ℝ} (ha : 0 < a) (hr : a < r) :
    (∫ z, (cutoff a r (overlap A z))^2 ∂area) ≤
      (∫ z, cutoff a r (overlap A z) ∂area) * (r * ∫ z, deriv (cutoff a r) (overlap A z) ∂area) := by
  have hi := (step_sobolev h.hol h.compact ha hr).trans (cutoff_cs h.hol h.compact ha hr)
  have he := flux h.hol h.compact (cutoff_contDiff a r) ha (fun _ hx => cutoff_zero hx)
  rw [← he] at hi
  rw [area_eq,area_eq,area_eq]
  have ht := mul_le_mul_of_nonneg_left hi (sq_nonneg π⁻¹)
  convert ht using 1 <;> field_simp

theorem high_shell {x r : ℝ} (hx : x < 1) (hu : u < x)
    (hr : level x < r) (hr' : r < 1) :
    x*(∫ z, cutoff (level x) r (overlap A z) ∂area) ≤
      ((1-x)^2*r)*(∫ z, deriv (cutoff (level x) r) (overlap A z) ∂area) := by
  have hp := level_pos (u₀.trans hu)
  have hi := integral_mono ((cutoff_int_second h.hol h.compact hp hr).const_mul x)
    ((cutoff_int_deriv h.hol h.compact hp hr).const_mul ((1-x)^2*r))
    (shell_weight h hx hu hr hr')
  have he := flux h.hol h.compact (cutoff_contDiff (level x) r) hp (fun _ ht => cutoff_zero ht)
  rw [integral_const_mul,integral_const_mul,← he] at hi
  rw [area_eq,area_eq]
  linarith only [mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr pi_pos.le)]

theorem Admissible.level_estimates :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), let m := tail A (level x)
      0 < m → 1 ≤ level x * raw A (level x) ∧
        (u < x → x*m ≤ (1-x)^2 * (level x * raw A (level x))) := by
  filter_upwards [h.shell_limit,ae_restrict_mem measurableSet_Ioo] with x hd hx
  have hp := level_pos hx.1
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] (level x)) (𝓝 (level x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  dsimp only
  intro hm
  constructor
  · have ht := le_of_tendsto_of_tendsto (h.cutoff_sq_limit hp)
      ((h.cutoff_limit hp).mul (hi.mul hd.cutoff_limit))
      (eventually_mem_nhdsWithin.mono fun r hr => low_shell h hp hr)
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using ht) hm
  · intro hu
    rw [← mul_assoc]
    refine le_of_tendsto_of_tendsto ((h.cutoff_limit hp).const_mul x)
      ((hi.const_mul ((1-x)^2)).mul hd.cutoff_limit) ?_
    filter_upwards [self_mem_nhdsWithin,hi.eventually (gt_mem_nhds (upper_lt hx.2 hu))]
      with r hr hr'
    exact high_shell h hx.2 hu hr hr'

end Strichartz.Free.Gauss.Line.Fock
