module

public import Strichartz.PacketMiddlePoint
import all Strichartz.PacketMiddlePoint
public import Strichartz.PacketMiddleMargin
import all Strichartz.PacketMiddleMargin
public import Strichartz.PacketPolynomialLimit
import all Strichartz.PacketPolynomialLimit
public import Strichartz.PacketLocalEquality
import all Strichartz.PacketLocalEquality
public import Strichartz.PacketNear
import all Strichartz.PacketNear

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A gap in the Gaussian overlap of near optimizers
The column bound and a pointwise inequality with zero cubic coefficient
suffice throughout 3/5 ≤ s ≤ 2. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

private theorem euler_small {K d s : ℝ} (hK : 0 < K) (hd : 0 ≤ d)
    (he : d ≤ K/10^14) (hs : 0 ≤ s) (hu : s ≤ 2) :
    (1+s)^(2/3:ℝ) * (d + √(2*K*d)*√s) < 1/200*K := by
  have h : √(2*K*d) ≤ K/10000 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_left he hK.le,sq_nonneg K]
  have h' : √s ≤ 2 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  refine lt_of_le_of_lt (mul_le_mul (factor_le hs (by linarith only [hu]))
    (add_le_add he (mul_le_mul h h' (sqrt_nonneg _) (by positivity))) (by positivity)
      (by norm_num)) ?_
  linarith only [hK]

variable {f g : H} {c s : ℝ}

theorem Closest.no_middle (a : Closest f g c s)
    (hd : value J - J f ≤ value J/10^14) (hs : 3/5 ≤ s) (hu : s ≤ 2) : False := by
  have hp := law.value_pos
  have hmax := law.le_value a.unit
  have hq := quadratic_gain a.gauss a.orthogonal a.curvature
  rw [(res_moments f g c).1,a.res_norm] at hq
  have ht := test_integral_vanish middle_point (purePower_vanish a.gauss a.ip)
    a.gauss a.pos.le a.scale
  have hl := euler_gaussian a.unit a.gauss.unit a.real_ip
  rw [a.scale,add_sub_cancel_left] at hl
  have hs' := a.nonneg
  have hm := mul_le_mul_of_nonneg_left hmax
    (by positivity : 0 ≤ 43/1000*((1+s)*(1+s)^(2/3:ℝ)))
  have hg := mul_le_mul_of_nonneg_left gaussian_le_value
    (by positivity : 0 ≤ 979/1000 + (394304/1000000*s + 61696/1000000*(3/5)))
  have he := euler_small hp (sub_nonneg.mpr hmax) hd hs' hu
  have h₁ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (1+s)^(2/3:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right (middle_margin hs hu) hp.le
  linarith only [ht,hq,hm,hg,he,h₁,h₂]

def ThirdOverlap (f : H) : Prop :=
  ∃ g : H, Gaussian g ∧ 1/3 ≤ ‖⟪f,g⟫_ℂ‖^2

theorem ThirdOverlap.high (h : ThirdOverlap f) (hf : ‖f‖ = 1)
    (hd : value J - J f ≤ value J/10^14) : HighOverlap f := by
  obtain ⟨u,hg,ho⟩ := h
  have hl : Large f := ⟨u,hg,lt_of_lt_of_le (by norm_num) ho⟩
  obtain ⟨g,c,s,a,_⟩ := closest_at_level hf hl
  have hmax : ‖⟪f,u⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖ :=
    le_of_mul_le_mul_left ((a.max _ hg).trans_eq a.norm_ip.symm) a.pos
  have ht := mul_le_mul_of_nonneg_left
    (ho.trans (pow_le_pow_left₀ (norm_nonneg _) hmax 2)) (sq_nonneg c)
  rw [← mul_pow,a.norm_ip,one_pow,a.scale] at ht
  have hs : s < 3/5 := lt_of_not_ge fun h => a.no_middle hd h (by linarith only [ht])
  refine ⟨g,a.gauss,?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos a.pos 2)
  rw [← mul_pow,a.norm_ip,one_pow,a.scale]
  linarith only [hs]

end Strichartz.Free.Gauss
