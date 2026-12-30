module

public import Strichartz.SixProbePath
import all Strichartz.SixProbePath
public import Strichartz.SignPlaneRadial
import all Strichartz.SignPlaneRadial
public import Strichartz.PolarDensity
import all Strichartz.PolarDensity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Actual planar radial Laguerre modes

We transport the physical centered Gaussian density to its exact exponential
radial law. This supplies physical Laguerre orthogonality, without numerical
moments or a postulated coefficient decomposition. -/
noncomputable section
open MeasureTheory Real Set
open scoped Classical InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss.Spectrum
open Strichartz.Projection.Schur.Planar

/-- Exact radial integration against the squared physical Gaussian. -/
theorem radial_integral {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x : Plane₂, ‖p x‖^2 * f (r*‖x-y‖^2)) = ∫ t, f t ∂law := by
  let g : ℝ → ℝ := fun t => exp (-t)*f t
  have hg : Continuous g := by unfold g; fun_prop
  have hrad : (∫ x : Plane₂, g (r*‖x‖^2)) = ∫ t, g (r*t) ∂Polar.energy := by
    rw [← Polar.radial_preserving.map_eq,
      integral_map Polar.radial_preserving.measurable.aemeasurable
        (show AEStronglyMeasurable (fun t : ℝ => g (r*t))
          (Measure.map (fun x : Plane₂ => ‖x‖^2) volume) from
          (hg.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)]
  calc
    _ = r/π * ∫ x : Plane₂, g (r*‖x-y‖^2) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [h] with x hx
      rw [hx]
      simp [g,neg_mul,mul_assoc]
    _ = r/π * ∫ x : Plane₂, g (r*‖x‖^2) := by
      rw [integral_sub_right_eq_self (fun x : Plane₂ => g (r*‖x‖^2)) y]
    _ = r * ∫ t in Ioi (0:ℝ), g (r*t) := by
      rw [hrad,Polar.energy,integral_smul_measure,ENNReal.toReal_ofReal pi_pos.le]
      simp only [smul_eq_mul]
      field_simp
    _ = ∫ t in Ioi (0:ℝ), g t := by
      rw [integral_comp_mul_left_Ioi g 0 hr,mul_zero,smul_eq_mul,
        ← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
    _ = ∫ t, f t ∂law := by
      rw [law,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with t
      simp [g,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]

/-- The actual physical radial Laguerre polynomials have orthogonal mass. -/
theorem radial_laguerre_inner {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) (n m : ℕ) :
    (∫ x : Plane₂, ‖p x‖^2 *
      (lag 0 n (r*‖x-y‖^2)*lag 0 m (r*‖x-y‖^2))) = if n=m then 1 else 0 := by
  have hc : Continuous (fun t : ℝ => lag 0 n t*lag 0 m t) := by
    unfold lag
    fun_prop
  rw [radial_integral h hr hc]
  have he := (moments.orthogonal 0 n m).2
  simpa [shape,modeSq,Gauss.Spectrum.rise,bin_nat] using he

def radialAtom (p : PlaneH) (r : ℝ) (y : Plane₂) (n : ℕ) (x : Plane₂) : ℂ :=
  p x * (lag 0 n (r*‖x-y‖^2):ℂ)

theorem radialAtom_sq (p : PlaneH) (r : ℝ) (y : Plane₂) (n : ℕ) (x : Plane₂) :
    ‖radialAtom p r y n x‖^2 = ‖p x‖^2 * (lag 0 n (r*‖x-y‖^2))^2 := by
  simp [radialAtom,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem radialAtom_mass {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) (n : ℕ) :
    (∫ x : Plane₂, ‖radialAtom p r y n x‖^2) = 1 := by
  simp_rw [radialAtom_sq]
  simpa only [pow_two,ite_true] using radial_laguerre_inner h hr n n

theorem radialAtom_mem {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) (n : ℕ) :
    MemLp (radialAtom p r y n) 2 volume := by
  have hc : Continuous (fun x : Plane₂ => (lag 0 n (r*‖x-y‖^2):ℂ)) := by
    unfold lag
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm
    ((Lp.aestronglyMeasurable p).mul hc.aestronglyMeasurable)).mpr ?_
  exact Integrable.of_integral_ne_zero ((radialAtom_mass h hr n).trans_ne one_ne_zero)

def radialMode (p : PlaneH) (r : ℝ) (y : Plane₂) (n : ℕ) : PlaneH :=
  if hm : MemLp (radialAtom p r y n) 2 volume then hm.toLp _ else 0

theorem radialMode_ae {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) (n : ℕ) :
    ⇑(radialMode p r y n) =ᵐ[volume] radialAtom p r y n := by
  rw [radialMode,dif_pos (radialAtom_mem h hr n)]
  exact (radialAtom_mem h hr n).coeFn_toLp

theorem radialMode_inner {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) (n m : ℕ) :
    ⟪radialMode p r y n,radialMode p r y m⟫_ℂ = if n=m then 1 else 0 := by
  have he : ⟪radialMode p r y n,radialMode p r y m⟫_ℂ =
      (↑(∫ x : Plane₂, ‖p x‖^2 *
        (lag 0 n (r*‖x-y‖^2)*lag 0 m (r*‖x-y‖^2))):ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [radialMode_ae h hr n,radialMode_ae h hr m] with x hn hm
    rw [RCLike.inner_apply',hn,hm,radialAtom,radialAtom,map_mul,Complex.conj_ofReal]
    calc
      _ = (conj (p x)*p x) *
          ((lag 0 n (r*‖x-y‖^2):ℂ)*(lag 0 m (r*‖x-y‖^2):ℂ)) := by ring
      _ = _ := by rw [Complex.conj_mul']; push_cast; ring
  rw [he,radial_laguerre_inner h hr]
  split_ifs <;> norm_num

theorem radialMode_orthonormal {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) : Orthonormal ℂ (radialMode p r y) := by
  rw [orthonormal_iff_ite]
  exact radialMode_inner h hr

theorem radialMode_zero {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) : radialMode p r y 0 = p := by
  apply Lp.ext
  filter_upwards [radialMode_ae h hr 0] with x hx
  simpa [radialAtom,lag,bin] using hx

theorem radialMode_one {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0<r) : radialMode p r y 1 = radial p r y := by
  apply Lp.ext
  filter_upwards [radialMode_ae h hr 1,radial_ae h hr] with x hx hy
  rw [hx,hy,radialAtom]
  congr 1
  norm_num [lag,bin,Finset.sum_range_succ]
  ring

end Strichartz.Free.Stability.SixProbe.RadialWitness
