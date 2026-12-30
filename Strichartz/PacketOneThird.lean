module

public import Strichartz.PacketMiddle
import all Strichartz.PacketMiddle

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exact norm from a maximizing sequence with squared Gaussian overlap ≥ 1/3 -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

variable {f g : H} {c s : ℝ}

theorem sharp_of_concentration (hf : ‖f‖ = 1) (hg : Gaussian g)
    (hd : value J - J f ≤ value J/10^14)
    (h : value J*(1-‖⟪f,g⟫_ℂ‖) ≤ 676*(value J-J f)) :
    J f ≤ constant ∧ (J f = constant → Gaussian f) := by
  have hp := law.value_pos
  have he : 999/1000 ≤ ‖⟪f,g⟫_ℂ‖ := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,hd,hp]
  exact near_sharp_unit hf ⟨g,hg,(show (256/257:ℝ) ≤ (999/1000:ℝ)^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) he 2)⟩

theorem third_overlap_sharp (hf : ‖f‖ = 1) (ho : ThirdOverlap f)
    (hd : value J - J f ≤ value J/10^14) :
    J f ≤ constant ∧ (J f = constant ↔ Gaussian f) := by
  obtain ⟨_,g,hg,he⟩ := high_overlap_estimate quadratic hf (ho.high hf hd) hd
  obtain ⟨h₁,h₂⟩ := sharp_of_concentration hf hg hd he
  exact ⟨h₁,h₂,fun h => h.value_eq⟩

theorem optimizer_one_third (hf : ‖f‖ = 1) (he : J f = value J)
    (ho : ThirdOverlap f) : Gaussian f ∧
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) := by
  have hp := law.value_pos
  have hd : value J - J f ≤ value J/10^14 := by rw [he,sub_self]; positivity
  have hh := ho.high hf hd
  exact ⟨optimizer_of_high_overlap quadratic hf he hh,
    best_of_high_optimizer quadratic hf he hh⟩

theorem value_of_frequent {u : ℕ → H}
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J)))
    (h : ∃ᶠ n in atTop, J (u n) ≤ constant) : value J = constant := by
  refine le_antisymm (le_of_not_gt fun hg => h ?_) gaussian_le_value
  exact (ht.eventually (lt_mem_nhds hg)).mono fun _ he => not_le_of_gt he

theorem near_eventually {u : ℕ → H}
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J))) :
    ∀ᶠ n in atTop, value J-J (u n) ≤ value J/10^14 := by
  have hp := law.value_pos
  have h : Tendsto (fun n => value J-J (u n)) atTop (𝓝 0) := by
    simpa using ht.const_sub (value J)
  exact (h.eventually (gt_mem_nhds (by positivity : (0:ℝ) < value J/10^14))).mono
    fun _ hd => hd.le

theorem one_third_value {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1)
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J)))
    (ho : ∃ᶠ n in atTop, ThirdOverlap (u n)) : value J = constant := by
  apply value_of_frequent ht
  intro h
  apply ho
  filter_upwards [h,near_eventually ht] with n hn hd hl
  exact hn (third_overlap_sharp (hu n) hl hd).1

theorem one_third_constant {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1)
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J)))
    (ho : ∃ᶠ n in atTop, ThirdOverlap (u n)) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  best_of_exact (one_third_value hu ht ho)

end Strichartz.Free.Gauss
