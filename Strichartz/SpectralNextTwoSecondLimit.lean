module

public import Strichartz.SpectralNextTwoInfinite
import all Strichartz.SpectralNextTwoInfinite

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual squared moving Gaussian moment is continuous under
bounded L² approximation. Its time integrability is proved directly. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Lens

theorem moving_form_real_integral (a c d : ℂ) (t : ℝ) (f : PlaneH) :
    (movingForm a c d t f f).re=
      ∫ x : Plane,movingValue a c d t x*‖planeRep f (t,x)‖^2 := by
  rw [moving_form_integral]
  have he : (fun x : Plane => (movingValue a c d t x:ℂ)*
      conj (planeRep f (t,x))*planeRep f (t,x))=
      (fun x => ((movingValue a c d t x*‖planeRep f (t,x)‖^2:ℝ):ℂ)) := by
    funext x
    rw [mul_assoc,Complex.conj_mul',←Complex.ofReal_pow,←Complex.ofReal_mul]
  rw [he,integral_complex_ofReal,Complex.ofReal_re]

theorem moving_form_real_sq_bound (a c d : ℂ) (t : ℝ) (f : PlaneH) :
    ((movingForm a c d t f f).re)^2≤‖f‖^4 := by
  have h := (Complex.abs_re_le_norm (movingForm a c d t f f)).trans
    (moving_form_bound a c d t f f)
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow] at h'
  nlinarith only [h']

theorem moving_second_integrable {a : ℂ} (ha : 0<a.re) (c d : ℂ) (f : PlaneH) :
    Integrable (fun t : ℝ => OscTime.μ a t*((movingForm a c d t f f).re)^2) := by
  apply ((OscTime.μ_integrable ha).mul_const (‖f‖^4)).mono'
  · exact (OscTime.μ_cont ha).aestronglyMeasurable.mul
      ((Complex.continuous_re.comp_aestronglyMeasurable
        (moving_form_measurable a c d f f)).pow 2)
  · filter_upwards with t
    rw [Real.norm_of_nonneg (mul_nonneg (OscTime.μ_pos ha t).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (moving_form_real_sq_bound a c d t f)
      (OscTime.μ_pos ha t).le

def movingSecond (a c d : ℂ) (f : PlaneH) : ℝ :=
  (25/9:ℝ)*∫ t : ℝ,OscTime.μ a t*((movingForm a c d t f f).re)^2

theorem moving_second_integral (a c d : ℂ) (f : PlaneH) :
    movingSecond a c d f=(25/9:ℝ)*∫ t : ℝ,OscTime.μ a t*
      (∫ x : Plane,movingValue a c d t x*‖planeRep f (t,x)‖^2)^2 := by
  simp only [movingSecond,moving_form_real_integral]

theorem moving_second_tendsto {a : ℂ} (ha : 0<a.re) (c d : ℂ)
    (f : ℕ → PlaneH) (g : PlaneH) (hfg : Tendsto f atTop (𝓝 g))
    (M : ℝ) (hM : 0≤M) (hb : ∀ N,‖f N‖≤M) :
    Tendsto (fun N => movingSecond a c d (f N)) atTop (𝓝 (movingSecond a c d g)) := by
  have ht : Tendsto (fun N => ∫ t : ℝ,OscTime.μ a t*((movingForm a c d t (f N) (f N)).re)^2)
      atTop (𝓝 (∫ t : ℝ,OscTime.μ a t*((movingForm a c d t g g).re)^2)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => OscTime.μ a t*M^4)
    · intro N
      exact (moving_second_integrable ha c d (f N)).aestronglyMeasurable
    · exact (OscTime.μ_integrable ha).mul_const _
    · intro N
      filter_upwards with t
      rw [Real.norm_of_nonneg (mul_nonneg (OscTime.μ_pos ha t).le (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ (OscTime.μ_pos ha t).le
      exact (moving_form_real_sq_bound a c d t (f N)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hb N) 4)
    · filter_upwards with t
      have hf := ((moving_form_continuous a c d t).tendsto (g,g)).comp
        (hfg.prodMk_nhds hfg)
      exact (((Complex.continuous_re.tendsto _).comp hf).pow 2).const_mul (OscTime.μ a t)
  exact ht.const_mul (25/9:ℝ)

theorem moving_second_le_of_approx {a : ℂ} (ha : 0<a.re) (c d : ℂ)
    (f : ℕ → PlaneH) (g : PlaneH) (hfg : Tendsto f atTop (𝓝 g))
    (M : ℝ) (hM : 0≤M) (hb : ∀ N,‖f N‖≤M) (K : ℝ)
    (hbound : ∀ N,movingSecond a c d (f N)≤K*‖f N‖^4) :
    movingSecond a c d g≤K*‖g‖^4 := by
  apply le_of_tendsto_of_tendsto (moving_second_tendsto ha c d f g hfg M hM hb)
    ((hfg.norm.pow 4).const_mul K)
  exact .of_forall hbound

theorem moving_second_le_of_basis {a : ℂ} (ha : 0<a.re) (c d : ℂ)
    (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) (K : ℝ)
    (hbound : ∀ N,movingSecond a c d (basisPartial b N g)≤K*‖basisPartial b N g‖^4) :
    movingSecond a c d g≤K*‖g‖^4 :=
  moving_second_le_of_approx ha c d (fun N => basisPartial b N g) g
    (basis_partial_tendsto b g) ‖g‖ (norm_nonneg _) (fun N => basis_partial_bound b N g) K hbound

end Strichartz.SpectralNextPlaneLimit
