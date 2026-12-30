module

public import Strichartz.RatPoint
import all Strichartz.RatPoint
public import Strichartz.RatMargin
import all Strichartz.RatMargin
public import Strichartz.PacketOneThird
import all Strichartz.PacketOneThird

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The squared Gaussian overlap threshold is 8/25. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

private theorem square_error {K d s : ℝ} (hK : 0 < K) (hd : 0 ≤ d)
    (he : d ≤ K/10^14) (hs : 0 ≤ s) (hu : s ≤ 17/8) :
    (1+s)^(2/3:ℝ) * (d + √(2*K*d)*√s) < 1/5000*K := by
  have h : √(2*K*d) ≤ K/1000000 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_left he hK.le,sq_nonneg K]
  have h' : √s ≤ 2 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  refine lt_of_le_of_lt (mul_le_mul (factor_le hs (by linarith only [hu]))
    (add_le_add he (mul_le_mul h h' (sqrt_nonneg _) (by positivity))) (by positivity)
      (by norm_num)) ?_
  linarith only [hK]

variable {f g : H} {c s : ℝ}

theorem Closest.no_square_interval (a : Closest f g c s)
    (hd : value J - J f ≤ value J/10^14) (hs : 3/5 ≤ s) (hu : s ≤ 17/8) : False := by
  have hp := law.value_pos
  have hmax := law.le_value a.unit
  have hq := quadratic_gain a.gauss a.orthogonal a.curvature
  rw [(res_moments f g c).1,a.res_norm] at hq
  have ht := test_integral_vanish square_point (purePower_vanish a.gauss a.ip)
    a.gauss a.pos.le a.scale
  have hl := euler_gaussian a.unit a.gauss.unit a.real_ip
  rw [a.scale,add_sub_cancel_left] at hl
  have hs' := a.nonneg
  have hm := mul_le_mul_of_nonneg_left hmax
    (by positivity : 0 ≤ 4267/100000*((1+s)*(1+s)^(2/3:ℝ)))
  have hg := mul_le_mul_of_nonneg_left gaussian_le_value
    (by positivity : 0 ≤ 9767/10000 + (394304/1000000*s + 61696/1000000*(3/5)))
  have he := square_error hp (sub_nonneg.mpr hmax) hd hs' hu
  have h₁ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (1+s)^(2/3:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right (square_margin hs hu) hp.le
  linarith only [ht,hq,hm,hg,he,h₁,h₂]

def SquareOverlap (f : H) : Prop :=
  ∃ g : H, Gaussian g ∧ 8/25 ≤ ‖⟪f,g⟫_ℂ‖^2

theorem SquareOverlap.high (h : SquareOverlap f) (hf : ‖f‖ = 1)
    (hd : value J - J f ≤ value J/10^14) : HighOverlap f := by
  obtain ⟨u,hg,ho⟩ := h
  have hl : Large f := ⟨u,hg,lt_of_lt_of_le (by norm_num) ho⟩
  obtain ⟨g,c,s,a,_⟩ := closest_at_level hf hl
  have hmax : ‖⟪f,u⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖ :=
    le_of_mul_le_mul_left ((a.max _ hg).trans_eq a.norm_ip.symm) a.pos
  have ht := mul_le_mul_of_nonneg_left
    (ho.trans (pow_le_pow_left₀ (norm_nonneg _) hmax 2)) (sq_nonneg c)
  rw [← mul_pow,a.norm_ip,one_pow,a.scale] at ht
  have hs : s < 3/5 := lt_of_not_ge fun h => a.no_square_interval hd h (by linarith only [ht])
  refine ⟨g,a.gauss,?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos a.pos 2)
  rw [← mul_pow,a.norm_ip,one_pow,a.scale]
  linarith only [hs]

theorem square_overlap_sharp (hf : ‖f‖ = 1) (ho : SquareOverlap f)
    (hd : value J - J f ≤ value J/10^14) :
    J f ≤ constant ∧ (J f = constant ↔ Gaussian f) := by
  obtain ⟨_,g,hg,he⟩ := high_overlap_estimate quadratic hf (ho.high hf hd) hd
  obtain ⟨h₁,h₂⟩ := sharp_of_concentration hf hg hd he
  exact ⟨h₁,h₂,fun h => h.value_eq⟩

theorem optimizer_eight_over_twenty_five (hf : ‖f‖ = 1) (he : J f = value J)
    (ho : SquareOverlap f) : Gaussian f ∧
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) := by
  have hp := law.value_pos
  have hd : value J - J f ≤ value J/10^14 := by rw [he,sub_self]; positivity
  have hh := ho.high hf hd
  exact ⟨optimizer_of_high_overlap quadratic hf he hh,
    best_of_high_optimizer quadratic hf he hh⟩

theorem eight_over_twenty_five_value {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1)
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J)))
    (ho : ∃ᶠ n in atTop, SquareOverlap (u n)) : value J = constant := by
  apply value_of_frequent ht
  intro h
  apply ho
  filter_upwards [h,near_eventually ht] with n hn hd hl
  exact hn (square_overlap_sharp (hu n) hl hd).1

theorem eight_over_twenty_five_constant {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1)
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J)))
    (ho : ∃ᶠ n in atTop, SquareOverlap (u n)) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  best_of_exact (eight_over_twenty_five_value hu ht ho)

end Strichartz.Free.Gauss
