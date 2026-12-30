module

public import Mathlib.Analysis.Complex.Liouville
import all Mathlib.Analysis.Complex.Liouville

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The scalar analytic step in the tangent estimate of Section 9.
Apply Cauchy's first derivative estimate to a disk automorphism and optimize
the radius. No boundary behavior on the unit circle is assumed. -/
noncomputable section
open Metric Real Filter
open scoped ComplexConjugate Topology
namespace Strichartz.Free.Stability

private theorem disk_identity (d : ℝ) (c z : ℂ) :
    ‖(d:ℂ) - conj c * z‖^2 - d*‖z-c‖^2 = (d-‖c‖^2)*(d-‖z‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

private theorem disk_den {d : ℝ} {c z : ℂ} (hc : ‖c‖^2 < d) (hz : ‖z‖^2 ≤ d) :
    (d:ℂ) - conj c * z ≠ 0 := by
  intro he
  have hd : 0 ≤ d := (sq_nonneg _).trans hz
  have h := congrArg norm (sub_eq_zero.mp he)
  rw [Complex.norm_real,Real.norm_of_nonneg hd,norm_mul,Complex.norm_conj] at h
  nlinarith only [h,hc,hz,sq_nonneg (‖c‖-‖z‖)]

theorem pick_disk {F : ℂ → ℂ} {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hF : DifferentiableOn ℂ F (closedBall 0 r))
    (hB : ∀ z ∈ closedBall (0:ℂ) r, ‖F z‖^2 ≤ d) (hc : ‖F 0‖^2 < d) :
    ‖deriv F 0‖^2*d*r^2 ≤ (d-‖F 0‖^2)^2 := by
  let W := fun z => (F z - F 0) / ((d:ℂ) - conj (F 0) * F z)
  have hden (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) :
      (d:ℂ) - conj (F 0) * F z ≠ 0 := disk_den hc (hB z hz)
  have hW : DifferentiableOn ℂ W (closedBall 0 r) :=
    (hF.sub_const _).div ((hF.const_mul _).const_sub _) hden
  have hw (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : ‖W z‖ ≤ 1 / √d := by
    have hz' := sphere_subset_closedBall hz
    unfold W
    rw [norm_div,div_le_div_iff₀ (norm_pos_iff.mpr (hden _ hz'))
      (sqrt_pos.mpr hd),one_mul]
    have hb := mul_nonneg (sub_pos.mpr hc).le (sub_nonneg.mpr (hB _ hz'))
    have he := disk_identity d (F 0) (F z)
    have h₁ : (‖F z - F 0‖ * √d)^2 ≤ ‖(d:ℂ)-conj (F 0) * F z‖^2 := by
      rw [mul_pow,sq_sqrt hd.le]
      linarith only [hb,he]
    exact le_of_sq_le_sq h₁ (norm_nonneg _)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hW.diffContOnCl_ball Set.Subset.rfl) hw
  have h0 := hF.differentiableAt (closedBall_mem_nhds (0:ℂ) hr)
  have h' : deriv W 0 = deriv F 0 / ((d:ℂ)-conj (F 0)*F 0) := by
    have hd0 := hden 0 (mem_closedBall_self hr.le)
    have hder := (h0.hasDerivAt.sub_const (F 0)).div
      ((h0.hasDerivAt.const_mul (conj (F 0))).const_sub (d:ℂ)) hd0
    rw [show deriv W 0 = _ from hder.deriv,sub_self,zero_mul,sub_zero]
    field_simp
  rw [h',mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sub,
    norm_div,Complex.norm_real,Real.norm_of_nonneg (sub_pos.mpr hc).le] at h
  have ht : ‖deriv F 0‖ * √d * r ≤ d - ‖F 0‖^2 := by
    rw [div_div,div_le_div_iff₀ (sub_pos.mpr hc) (mul_pos (sqrt_pos.mpr hd) hr),
      one_mul,← mul_assoc] at h
    exact h
  have hh := pow_le_pow_left₀ (by positivity) ht 2
  rwa [mul_pow,mul_pow,sq_sqrt hd.le] at hh

private theorem disk_radius {F : ℂ → ℂ} {m s : ℝ} (hm : 0 < m) (hs : 0 < s)
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hB : ∀ z ∈ ball (0:ℂ) 1, ‖F z‖^2*(1-‖z‖^2) ≤ m) :
    ‖deriv F 0‖^2 * s ≤ (m+s-‖F 0‖^2)^2 := by
  have hc : ‖F 0‖^2 ≤ m := by simpa using hB 0 (mem_ball_self one_pos)
  let r := √(s/(m+s))
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = s/(m+s) := sq_sqrt (by positivity)
  have hr1 : r < 1 := by
    have ht : r^2 < 1 := hr2.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
    nlinarith
  have hi : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hb (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) : ‖F z‖^2 ≤ m+s := by
    have hh : ‖z‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hz
    have hh' : ‖z‖^2 ≤ s/(m+s) := (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq hr2
    have ha := (le_div_iff₀ (show 0 < m+s by positivity)).mp hh'
    apply le_of_mul_le_mul_right _ (show 0 < 1-‖z‖^2 by nlinarith)
    linarith only [hB z (hi hz),ha]
  have h := pick_disk hr (show 0 < m+s by positivity) (hF.mono hi) hb (by linarith)
  rwa [hr2,mul_assoc,mul_div_cancel₀ _ (by positivity : m+s ≠ 0)] at h

private theorem disk_tangent_pos {F : ℂ → ℂ} {m : ℝ} (hm : 0 < m)
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hB : ∀ z ∈ ball (0:ℂ) 1, ‖F z‖^2*(1-‖z‖^2) ≤ m) :
    ‖deriv F 0‖^2 ≤ 4*(m-‖F 0‖^2) := by
  have hc : ‖F 0‖^2 ≤ m := by simpa using hB 0 (mem_ball_self one_pos)
  rcases hc.eq_or_lt with he|he
  · by_contra! hn
    have hpos : 0 < ‖deriv F 0‖^2/2 := by linarith
    have hh := disk_radius hm hpos hF hB
    rw [he] at hh
    nlinarith only [hh,sq_pos_of_pos hpos]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr he)
  linarith only [disk_radius hm (sub_pos.mpr he) hF hB]

/-- If a holomorphic pairing has squared growth at most m/(1-|z|²),
then the squared first derivative is at most four times its gap at zero. -/
theorem disk_tangent {F : ℂ → ℂ} {m : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hB : ∀ z ∈ ball (0:ℂ) 1, ‖F z‖^2*(1-‖z‖^2) ≤ m) :
    ‖deriv F 0‖^2 ≤ 4*(m-‖F 0‖^2) := by
  by_cases h : 0 < m
  · exact disk_tangent_pos h hF hB
  have hc : ‖F 0‖^2 ≤ m := by simpa using hB 0 (mem_ball_self one_pos)
  have hm : m = 0 := le_antisymm (le_of_not_gt h) ((sq_nonneg _).trans hc)
  by_contra! hn
  have hp : 0 < ‖deriv F 0‖^2/8 := by linarith
  have hh := disk_tangent_pos hp hF (fun z hz => (hB z hz).trans (hm.trans_le hp.le))
  linarith only [hp,hh,sq_nonneg ‖F 0‖]

end Strichartz.Free.Stability
