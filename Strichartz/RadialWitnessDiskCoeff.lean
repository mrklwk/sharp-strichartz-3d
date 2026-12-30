module

public import Strichartz.RadialWitnessLaplace
import all Strichartz.RadialWitnessLaplace
public import Mathlib.Analysis.Analytic.IsolatedZeros
import all Mathlib.Analysis.Analytic.IsolatedZeros

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Coefficients of the physical planar disk in the actual Laguerre modes -/
noncomputable section
open MeasureTheory Real Set Metric Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss.Spectrum

/-- Real disk points have a real multiplier of their original Gaussian. -/
theorem disk_real_ae {p : PlaneH} {r z : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) (hz : |z|<1) :
    ∀ᵐ x ∂volume, disk p r y (z:ℂ) x = p x *
      (((1-z)⁻¹*exp (-(z/(1-z))*(r*‖x-y‖^2)) : ℝ):ℂ) := by
  have hz' : ‖(z:ℂ)‖<1 := by simpa using hz
  filter_upwards [disk_ae h hr hz'] with x hx
  rw [hx]
  have he : -((r:ℂ)*(z:ℂ)/(1-(z:ℂ)))*(↑‖x-y‖:ℂ)^2 =
      ((-(z/(1-z))*(r*‖x-y‖^2) : ℝ):ℂ) := by
    push_cast
    ring
  rw [he,← Complex.ofReal_exp]
  push_cast
  ring

/-- Exact physical Laguerre coefficients first on the real diameter. -/
theorem disk_real_coefficient {p : PlaneH} {r z : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) (hz : |z|<1) (n : ℕ) :
    ⟪radialMode p r y n,disk p r y (z:ℂ)⟫_ℂ = (z:ℂ)^n := by
  have hz1 : z<1 := lt_of_le_of_lt (le_abs_self z) hz
  have he : ⟪radialMode p r y n,disk p r y (z:ℂ)⟫_ℂ =
      (↑((1-z)⁻¹ * ∫ x : Plane₂, ‖p x‖^2 *
        (lag 0 n (r*‖x-y‖^2)*exp (-(z/(1-z))*(r*‖x-y‖^2)))):ℂ) := by
    rw [← integral_const_mul,← integral_complex_ofReal,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [radialMode_ae h hr n,disk_real_ae h hr hz] with x hx hd
    rw [RCLike.inner_apply',hx,hd,radialAtom,map_mul,Complex.conj_ofReal]
    calc
      _ = (conj (p x)*p x) * ((lag 0 n (r*‖x-y‖^2):ℂ)*
        (((1-z)⁻¹*exp (-(z/(1-z))*(r*‖x-y‖^2)):ℝ):ℂ)) := by ring
      _ = _ := by rw [Complex.conj_mul']; push_cast; ring
  have hc : Continuous (fun t : ℝ => lag 0 n t*exp (-(z/(1-z))*t)) := by
    unfold lag
    fun_prop
  rw [he,radial_integral h hr hc,tilted_laguerre_mean n hz1,
    ← mul_assoc,inv_mul_cancel₀ (by linarith : (1:ℝ)-z≠0),one_mul,Complex.ofReal_pow]

/-- Exact coefficients throughout the complex disk, by holomorphic uniqueness. -/
theorem disk_coefficient {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) {z : ℂ} (hz : ‖z‖<1) (n : ℕ) :
    ⟪radialMode p r y n,disk p r y z⟫_ℂ = z^n := by
  let f : ℂ → ℂ := fun w => ⟪radialMode p r y n,disk p r y w⟫_ℂ
  have hf : AnalyticOnNhd ℂ f (ball 0 1) :=
    (direction.holomorphic (radialMode p r y n) h hr).analyticOnNhd isOpen_ball
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => w^n) (ball 0 1) := by
    intro w hw
    fun_prop
  have hcl : (0:ℂ) ∈ closure ({w : ℂ | f w=w^n} \ {(0:ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min ε 1 / 2
    have ht0 : 0<t := div_pos (lt_min hε (by norm_num)) (by norm_num)
    have ht1 : t<1 := by have hh := min_le_right ε (1:ℝ); dsimp [t]; linarith
    have htε : t<ε := by have hh := min_le_left ε (1:ℝ); dsimp [t]; linarith
    refine ⟨(t:ℂ),⟨?_,?_⟩,?_⟩
    · exact disk_real_coefficient h hr (by rw [abs_of_pos ht0]; exact ht1) n
    · simp [ht0.ne']
    · simpa [dist_eq_norm,abs_of_pos ht0] using htε
  have he := hf.eqOn_of_preconnected_of_mem_closure hg (convex_ball (0:ℂ) (1:ℝ)).isPreconnected
    (mem_ball_self (by norm_num : (0:ℝ)<1)) hcl
  exact he (by simpa using hz)

end Strichartz.Free.Stability.SixProbe.RadialWitness
