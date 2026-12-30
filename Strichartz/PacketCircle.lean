module

public import Strichartz.PacketCircleSeries
import all Strichartz.PacketCircleSeries
public import Strichartz.SharpGaussPureCircle
import all Strichartz.SharpGaussPureCircle

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Quadratic angular averages for the packet integral -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss
open Lens

private def phase (θ : ℝ) := diskPoint θ ^ 2

private theorem phase_continuous : Continuous phase :=
  ((continuous_circleMap 0 1).comp continuous_id.neg).pow 2

private theorem phase_norm (θ : ℝ) : ‖phase θ‖ = 1 := by
  simp [phase, diskPoint, norm_pow, norm_circleMap_zero]

private theorem phase_mean (n : ℕ) :
    (∫ θ in window, phase θ ^ n) = (π:ℂ) * (0:ℂ)^n := by
  have h := half_mean (F := fun t => (t^2)^n) (by fun_prop)
  simp only [neg_sq, zero_pow (by decide : 2 ≠ 0)] at h
  unfold phase
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [two_mul, h, mul_assoc]

private theorem phase_orthogonal_le (j k : ℕ) (hle : k ≤ j) :
    (∫ θ in window, phase θ ^ j * conj (phase θ) ^ k) =
      if j = k then (π:ℂ) else 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hm (θ : ℝ) : phase θ ^ (k + d) * conj (phase θ) ^ k = phase θ ^ d := by
    have hc : phase θ * conj (phase θ) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, phase_norm]
      norm_num
    rw [pow_add, mul_right_comm, ← mul_pow, hc, one_pow, one_mul]
  simp_rw [hm]
  rw [phase_mean]
  by_cases hd : d = 0 <;> simp [hd]

private theorem phase_orthogonal (j k : ℕ) :
    (∫ θ in window, phase θ ^ j * conj (phase θ) ^ k) =
      if j = k then (π:ℂ) else 0 := by
  rcases le_total k j with hl|hl
  · exact phase_orthogonal_le j k hl
  · have h := congrArg (conj : ℂ → ℂ) (phase_orthogonal_le k j hl)
    erw [← integral_conj (𝕜 := ℂ) (f := fun θ => phase θ ^ k * conj (phase θ) ^ j)] at h
    simpa only [map_mul, map_pow, starRingEnd_self_apply, apply_ite, Complex.conj_ofReal,
      map_zero, mul_comm, eq_comm] using h

/-- Angular integration of a quadratic exponential selects exactly the diagonal. -/
theorem quadratic_circle_hasSum (a b : ℝ) :
    HasSum (fun j : ℕ => (π:ℂ) * ↑((a*b)^j / (j.factorial:ℝ)^2))
      (∫ θ in window, Complex.exp (-(↑a * (diskPoint θ)^2 + ↑b * (conj (diskPoint θ))^2))) := by
  haveI : IsFiniteMeasure (volume.restrict window) := by
    constructor
    rw [Measure.restrict_apply_univ, window, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  simpa only [phase, map_pow] using
    orthogonal_exp_hasSum (μ := volume.restrict window) a b
      phase_continuous phase_norm phase_orthogonal

theorem quadratic_circle_integral (a b : ℝ) :
    (∫ θ in window, Complex.exp (-(↑a * (diskPoint θ)^2 + ↑b * (conj (diskPoint θ))^2))) =
      (π:ℂ) * ↑(∑' j : ℕ, (a*b)^j / (j.factorial:ℝ)^2) :=
  (quadratic_circle_hasSum a b).unique
    ((Complex.hasSum_ofReal.mpr (quadratic_circle_summable a b).hasSum).mul_left (π:ℂ))

theorem quadratic_circle_hasSum_re (a b : ℝ) :
    HasSum (fun j : ℕ => π * ((a*b)^j / (j.factorial:ℝ)^2))
      (∫ θ in window, (Complex.exp (-(↑a * (diskPoint θ)^2 + ↑b * (conj (diskPoint θ))^2))).re) := by
  have hc : Continuous diskPoint := (continuous_circleMap 0 1).comp continuous_id.neg
  have he : Continuous (fun θ =>
      Complex.exp (-(↑a * (diskPoint θ)^2 + ↑b * (conj (diskPoint θ))^2))) := by fun_prop
  have hi : IntegrableOn (fun θ =>
      Complex.exp (-(↑a * (diskPoint θ)^2 + ↑b * (conj (diskPoint θ))^2))) window :=
    he.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hr := Complex.hasSum_re (quadratic_circle_hasSum a b)
  have heq : (∫ θ in window,
      (Complex.exp (-(↑a * (diskPoint θ)^2 + ↑b * (conj (diskPoint θ))^2))).re) =
      (∫ θ in window, Complex.exp (-(↑a * (diskPoint θ)^2 + ↑b * (conj (diskPoint θ))^2))).re :=
    integral_re hi
  rw [heq]
  simpa only [← Complex.ofReal_mul, Complex.ofReal_re] using hr

/-- Specialization with the coefficients from the packet cross term. -/
theorem packet_circle_hasSum_re (r t : ℝ) :
    HasSum (fun j : ℕ => π * ((r^2 * t^2 / 100)^j / (j.factorial:ℝ)^2))
      (∫ θ in window,
        (Complex.exp (-1/10*((↑r:ℂ)^2*conj (diskPoint θ)^2+(↑t:ℂ)^2*(diskPoint θ)^2))).re) := by
  have he (z : ℂ) : -1/10*((↑r:ℂ)^2*conj z^2+(↑t:ℂ)^2*z^2) =
      -(↑(t^2 / 10 : ℝ) * z^2 + ↑(r^2 / 10 : ℝ) * (conj z)^2) := by
    push_cast
    ring
  simp_rw [he]
  rw [show r^2 * t^2 / 100 = (t^2 / 10)*(r^2 / 10) by ring]
  exact quadratic_circle_hasSum_re _ _

end Strichartz.Free.Gauss
