module

public import Strichartz.LensOrbit
import all Strichartz.LensOrbit
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import all Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The free spacetime integral of the Gaussian

A spatial dilation at fixed time reduces the integral to the ground-state
Gaussian integral. The remaining time integral is evaluated by the arctangent.
Positivity of these two integrals also yields the integrability needed for
Fubini's theorem, including for measurable members of the free orbit.
-/

noncomputable section
open MeasureTheory Real

namespace Strichartz.Lens

variable {u v : ℝ × Space → ℂ}

private theorem slice_dilation {t r : ℝ} {s : Space} {g : Space → ℂ} (hr : 0 < r)
    (h : ∀ᵐ x ∂volume, ‖u (t,x)‖ = r^(3/2:ℝ) * ‖g (r • x + s)‖) :
    slice u t = r^2 * ∫ x : Space, density (g x) := by
  letI := haar
  let f (x : Space) := density (g x)
  have he : slice u t = ∫ x : Space, r^5 * f (r • x + s) := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    exact pow_scale hr hx
  rw [he, integral_const_mul, dilate (fun x => f (x+s)) hr.ne',
    abs_of_pos (by positivity), integral_add_right_eq_self f s]
  change r^5 * ((r^3)⁻¹ * ∫ x, f x) = r^2 * ∫ x, f x
  field_simp

/-- The spatial integral is a multiple of the Cauchy density. -/
theorem slice_free_gaussian {t : ℝ}
    (h : ∀ᵐ x : Space ∂volume, ‖u (t,x)‖ =
      π ^ (-3/4:ℝ) * (1+4*t^2)^(-3/4:ℝ) * exp (-radiusSq x/(2*(1+4*t^2)))) :
    slice u t = (1+4*t^2)⁻¹ * Strichartz.Space.gaussDen := by
  let d := 1 + 4*t^2
  have hd : 0 < d := by unfold d; positivity
  let r := d^(-1/2 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = d⁻¹ := by
    unfold r
    rw [← Real.rpow_mul_natCast hd.le, show (-1/2:ℝ)*(↑(2:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hr3 : r^(3/2:ℝ) = d^(-3/4:ℝ) := by
    unfold r
    rw [← Real.rpow_mul hd.le]
    norm_num
  have hs (x : Space) : radiusSq (r • x) = r^2 * radiusSq x := by
    simp only [radiusSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [← ground_density, ← show r^2 = (1+4*t^2)⁻¹ from hr2]
  apply slice_dilation (s := 0) hr
  filter_upwards [h] with x hx
  rw [hx, add_zero, ground_norm, hs, hr2, hr3]
  have he : -(d⁻¹ * radiusSq x) / 2 = -radiusSq x/(2*d) := by ring
  rw [he]
  unfold d
  ring

private theorem integral_free_gaussian
    (h : ∀ t : ℝ, ∀ᵐ x : Space ∂volume, ‖u (t,x)‖ =
      π ^ (-3/4:ℝ) * (1+4*t^2)^(-3/4:ℝ) * exp (-radiusSq x/(2*(1+4*t^2)))) :
    (∫ t, slice u t) = constant := by
  have htime : (∫ t : ℝ, (1+4*t^2)⁻¹) = 2⁻¹ * π := by
    have he := rescale_time (fun s : ℝ => (1+s^2)⁻¹) (by norm_num : (0:ℝ) < 2) 0
    simpa only [add_zero, mul_pow, show (2:ℝ)^2 = 4 by norm_num,
      integral_univ_inv_one_add_sq] using he
  simp_rw [fun t => slice_free_gaussian (u := u) (t := t) (h t)]
  rw [integral_mul_const, htime]
  unfold Strichartz.Space.gaussDen constant
  have hp := pi_pos
  field_simp

/-- The value is unchanged by the free symmetries, without any integrability
assumption on the transformed field. -/
theorem Orbit.mass_free_gaussian (ho : Orbit v u) (hv : Measurable v)
    (h : ∀ t : ℝ, ∀ᵐ x : Space ∂volume, ‖u (t,x)‖ =
      π ^ (-3/4:ℝ) * (1+4*t^2)^(-3/4:ℝ) * exp (-radiusSq x/(2*(1+4*t^2)))) :
    mass volume v = constant := by
  have ht : (∫ t, slice v t) = constant := ho.integral.trans (integral_free_gaussian h)
  have htime : Integrable (slice v) := Integrable.of_integral_ne_zero (ht ▸ constant_pos.ne')
  have hm : Measurable (fun z => density (v z)) := hv.norm.pow_const _
  have hi : Integrable (fun z => density (v z)) (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · obtain ⟨a,b,s,ha,he⟩ := ho
      filter_upwards [he] with t he'
      apply Integrable.of_integral_ne_zero
      change slice v t ≠ 0
      have hs : slice v t = a^2 * slice u (a^2*t+b) :=
        slice_dilation (g := fun x => u (a^2*t+b,x)) (s := s t) ha he'
      rw [hs, slice_free_gaussian (u := u) (h _)]
      have hp := den_pos
      positivity
    · have hn (z : ℂ) : ‖density z‖ = density z :=
        Real.norm_of_nonneg (by unfold density; positivity)
      apply htime.congr
      filter_upwards [] with t
      unfold slice
      symm
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => hn (v (t,y))
  change (∫ z, density (v z)) = constant
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  exact ht

theorem mass_free_gaussian (hu : Measurable u)
    (h : ∀ t : ℝ, ∀ᵐ x : Space ∂volume, ‖u (t,x)‖ =
      π ^ (-3/4:ℝ) * (1+4*t^2)^(-3/4:ℝ) * exp (-radiusSq x/(2*(1+4*t^2)))) :
    mass volume u = constant := by
  have ho : Orbit u u := by
    refine ⟨1, 0, fun _ => 0, one_pos, ?_⟩
    simp
  exact ho.mass_free_gaussian hu h

end Strichartz.Lens
