module

public import Strichartz.Sharp3D
import all Strichartz.Sharp3D

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The sharp constant and rigidity from squared overlap at least five eighths

At this level the closest Gaussian has squared residual at most three fifths.
Hence only the quadratic estimate is needed in the mixed-moment argument.
-/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology InnerProductSpace ENNReal
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

/-- Squared overlap for unit input, with the endpoint included. -/
def HighOverlap (f : H) : Prop := ∃ g : H, Gaussian g ∧ 5/8 ≤ ‖⟪f,g⟫_ℂ‖^2

theorem HighOverlap.closest {f : H} (hl : HighOverlap f) (hf : ‖f‖ = 1) :
    ∃ (g : H) (c s : ℝ), Closest f g c s ∧ s ≤ 3/5 := by
  obtain ⟨u,hu,hh⟩ := hl
  have hl' : Large f := ⟨u,hu,lt_of_lt_of_le (by norm_num) hh⟩
  obtain ⟨g,c,s,a,_⟩ := closest_at_level hf hl'
  refine ⟨g,c,s,a,?_⟩
  have hmax : ‖⟪f,u⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖ :=
    le_of_mul_le_mul_left ((a.max _ hu).trans_eq a.norm_ip.symm) a.pos
  have ht := mul_le_mul_of_nonneg_left
    (hh.trans (pow_le_pow_left₀ (norm_nonneg _) hmax 2)) (sq_nonneg c)
  rw [← mul_pow, a.norm_ip, one_pow, a.scale] at ht
  linarith only [ht]

variable (h : ∀ {g v : H}, Gaussian g → TangentZero g v →
  quad g v ≤ 4656/10000*‖v‖^2*Lens.constant)
include h

theorem high_overlap_estimate {f : H} (hf : ‖f‖ = 1) (hl : HighOverlap f)
    (hd : value J-J f ≤ value J/10^14) :
    value J - constant ≤ 180000*(value J-J f) ∧
    ∃ g : H, Gaussian g ∧ value J*(1-‖⟪f,g⟫_ℂ‖) ≤ 676*(value J-J f) := by
  obtain ⟨g,c,s,a,hu⟩ := hl.closest hf
  have hq := h a.gauss a.orthogonal
  rw [(res_moments f g c).1, a.res_norm] at hq
  have hb : Mixed f g c s := ⟨fun _ => hq, fun hs => (not_lt.mpr hu hs).elim⟩
  have he := a.estimate (hu.trans (by norm_num)) hd (fun _ => hb)
  exact ⟨he.1,g,a.gauss,he.2⟩

/-- No compactness of the maximizing sequence itself is needed. -/
theorem exact_of_high_overlap {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1)
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J)))
    (hl : ∃ᶠ n in atTop, HighOverlap (u n)) :
    value J = constant := by
  refine le_antisymm (le_of_not_gt fun hk => hl ?_) gaussian_le_value
  have hd : Tendsto (fun n => value J-J (u n)) atTop (𝓝 0) := by
    simpa using ht.const_sub (value J)
  have hp := law.value_pos
  have h₁ := hd.eventually (gt_mem_nhds (by positivity : (0:ℝ) < value J/10^14))
  have h₂ := hd.eventually (gt_mem_nhds
    (div_pos (sub_pos.mpr hk) (by norm_num : (0:ℝ) < 180000)))
  filter_upwards [h₁,h₂] with n hd₁ hd₂ hn
  have he := (high_overlap_estimate h (hu n) hn (le_of_lt hd₁)).1
  change value J-J (u n) < (value J-constant)/180000 at hd₂
  linarith only [he,hd₂]

theorem best_of_high_overlap {u : ℕ → H} (hm : ∀ n, Maximizer J (A n) (u n))
    (hl : ∃ᶠ n in atTop, HighOverlap (u n)) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  best_of_exact (exact_of_high_overlap h (fun n => (hm n).1) (limits hm).2.2.2 hl)

theorem optimizer_of_high_overlap {f : H} (hf : ‖f‖ = 1) (he : J f = value J)
    (hl : HighOverlap f) : Gaussian f := by
  have hp := law.value_pos
  have hd : value J-J f ≤ value J/10^14 := by rw [he,sub_self]; positivity
  obtain ⟨_,g,hg,hi⟩ := high_overlap_estimate h hf hl hd
  rw [he,sub_self,mul_zero] at hi
  have hr : 1 ≤ ‖⟪f,g⟫_ℂ‖ := sub_nonpos.mp (nonpos_of_mul_nonpos_right hi hp)
  obtain ⟨v,c,s,a,_⟩ := hl.closest hf
  have ht : c ≤ 1 := by
    simpa using (mul_le_mul_of_nonneg_left hr a.pos.le).trans (a.max g hg)
  have hz : s = 0 := by nlinarith only [a.pos,ht,a.scale,a.nonneg]
  rw [a.eq_zero hz]
  exact a.gauss

theorem best_of_high_optimizer {f : H} (hf : ‖f‖ = 1) (he : J f = value J)
    (hl : HighOverlap f) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  best_of_exact (he.symm.trans (optimizer_of_high_overlap h hf he hl).value_eq)

end Strichartz.Free.Gauss
