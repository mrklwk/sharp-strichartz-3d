module

public import Strichartz.SmoothMaxBall
import all Strichartz.SmoothMaxBall
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Mathlib.Analysis.SpecialFunctions.Pow.Real

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Maximizing a continuous positive-degree homogeneous functional after smoothing -/
noncomputable section
open Filter Set Metric
open scoped Topology
namespace Strichartz.Free.SmoothMax
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Only homogeneity for nonnegative real multiples is needed. -/
structure Law (J : V → ℝ) (p : ℝ) : Prop where
  degree : 0 < p
  continuous : Continuous J
  nonneg : ∀ x, 0 ≤ J x
  positive : ∃ x, 0 < J x
  scale : ∀ (r : ℝ), 0 ≤ r → ∀ x, J ((r:ℂ) • x) = r ^ p * J x

def value (J : V → ℝ) : ℝ := sSup (J '' {x | ‖x‖ = 1})

def Maximizer (J : V → ℝ) (S : V →L[ℂ] V) (x : V) : Prop :=
  ‖x‖ = 1 ∧ ∀ y, ‖y‖ = 1 → J (S y) ≤ J (S x)

variable {J : V → ℝ} {p : ℝ}

theorem Law.zero (h : Law J p) : J 0 = 0 := by
  simpa only [Complex.ofReal_zero,zero_smul,Real.zero_rpow h.degree.ne',zero_mul]
    using h.scale 0 le_rfl 0

private theorem norm_scale {r : ℝ} (hr : 0 ≤ r) (x : V) :
    ‖(r:ℂ) • x‖ = r * ‖x‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr]

private theorem unit_direction {x : V} (hx : x ≠ 0) :
    ‖((‖x‖⁻¹:ℝ):ℂ) • x‖ = 1 := by
  rw [norm_scale (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem Law.normalize (h : Law J p) (x : V) :
    ∃ y : V, ‖y‖ = 1 ∧ (↑‖x‖:ℂ) • y = x := by
  by_cases hx : x = 0
  · obtain ⟨u,hu⟩ := h.positive
    have hn : u ≠ 0 := by
      intro he
      rw [he,h.zero] at hu
      exact lt_irrefl _ hu
    exact ⟨_,unit_direction hn,by simp [hx]⟩
  · refine ⟨_,unit_direction hx,?_⟩
    rw [Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))]

theorem Law.bounded (h : Law J p) : BddAbove (J '' {x | ‖x‖ = 1}) := by
  have he : ∀ᶠ x in 𝓝 (0:V), J x < 1 :=
    (h.continuous.tendsto 0).eventually (gt_mem_nhds (by rw [h.zero]; norm_num))
  obtain ⟨δ,hδ,hu⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨1 / (δ/2)^p,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change ‖x‖ = 1 at hx
  have hn : dist (((δ/2:ℝ):ℂ) • x) 0 < δ := by
    rw [dist_zero_right,norm_scale (by positivity),hx,mul_one]
    linarith
  have hj := hu hn
  rw [h.scale _ (by positivity)] at hj
  exact (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le hj.le)

theorem Law.le_value (h : Law J p) {x : V} (hx : ‖x‖ = 1) : J x ≤ value J :=
  le_csSup h.bounded ⟨x,hx,rfl⟩

theorem Law.bound (h : Law J p) (x : V) : J x ≤ ‖x‖^p * value J := by
  obtain ⟨y,hy,he⟩ := h.normalize x
  have hscale := h.scale ‖x‖ (norm_nonneg _) y
  rw [he] at hscale
  exact hscale.trans_le (mul_le_mul_of_nonneg_left (h.le_value hy) (by positivity))

theorem Law.value_pos (h : Law J p) : 0 < value J := by
  obtain ⟨x,hx⟩ := h.positive
  by_contra! hn
  exact hx.not_ge ((h.bound x).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn))

theorem Law.ball_bound (h : Law J p) {x : V} (hx : ‖x‖ ≤ 1) : J x ≤ value J :=
  (h.bound x).trans (mul_le_of_le_one_left h.value_pos.le
    (Real.rpow_le_one (norm_nonneg _) hx h.degree.le))

variable [CompleteSpace V]

/-- A maximizing input exists even if the compact operator has a kernel or vanishes. -/
theorem Law.attains (h : Law J p) (S : V →L[ℂ] V) (hS : IsCompactOperator S) :
    ∃ x, Maximizer J S x := by
  have hn : (S '' closedBall (0:V) 1).Nonempty :=
    ⟨_,0,mem_closedBall_self (by norm_num),rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,hmax⟩ :=
    (compact_image_ball S hS).exists_isMaxOn hn h.continuous.continuousOn
  obtain ⟨y,hy,he⟩ := h.normalize x
  rw [mem_closedBall_zero_iff] at hx
  have hscale := h.scale ‖x‖ (norm_nonneg _) (S y)
  rw [← map_smul,he] at hscale
  have hxy : J (S x) ≤ J (S y) :=
    hscale.trans_le (mul_le_of_le_one_left (h.nonneg _)
      (Real.rpow_le_one (norm_nonneg _) hx h.degree.le))
  refine ⟨y,hy,fun z hz => le_trans ?_ hxy⟩
  exact hmax (show S z ∈ S '' closedBall (0:V) 1 from
    ⟨z,mem_closedBall_zero_iff.mpr hz.le,rfl⟩)

end Strichartz.Free.SmoothMax
