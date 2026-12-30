module

public import Strichartz.SpectralNextTwoMean
import all Strichartz.SpectralNextTwoMean
public import Strichartz.LeaderOrth
import all Strichartz.LeaderOrth
public import Strichartz.HermiteMovingOperator
import all Strichartz.HermiteMovingOperator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all Mathlib.MeasureTheory.Integral.DominatedConvergence

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! L² continuity of the actual moving planar Gaussian time moment. -/
noncomputable section
open MeasureTheory Real Polynomial Finset Filter
open scoped ComplexConjugate InnerProductSpace Topology
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens
set_option maxHeartbeats 1200000

def movingValue (a c d : ℂ) (t : ℝ) (x : Plane) : ℝ :=
  movingWeight X a c t x.1*movingWeight X a d t x.2

theorem moving_value_nonneg (a c d : ℂ) (t : ℝ) (x : Plane) : 0≤movingValue a c d t x := by
  simp only [movingValue,movingWeight,Polynomial.eval_X]
  exact mul_nonneg (GaussianMoments.coordinate_pos _).le (GaussianMoments.coordinate_pos _).le

theorem moving_value_le_one (a c d : ℂ) (t : ℝ) (x : Plane) : movingValue a c d t x≤1 := by
  simp only [movingValue,movingWeight,Polynomial.eval_X]
  exact (mul_le_mul (GaussianMoments.coordinate_le_one _) (GaussianMoments.coordinate_le_one _)
    (GaussianMoments.coordinate_pos _).le zero_le_one).trans_eq (mul_one _)

theorem moving_value_measurable (a c d : ℂ) :
    Measurable (fun z : ℝ × Plane => movingValue a c d z.1 z.2) := by
  unfold movingValue movingWeight GaussianMoments.coordinate nu Line.Fock.Basis.center denom
  simp only [Polynomial.eval_X]
  fun_prop

def movingMask (a c d : ℂ) (t : ℝ) : Smooth.Weight Plane where
  val := movingValue a c d t
  meas := by
    unfold movingValue movingWeight GaussianMoments.coordinate
    simp only [Polynomial.eval_X]
    fun_prop
  bound x := (abs_of_nonneg (moving_value_nonneg a c d t x)).trans_le
    (moving_value_le_one a c d t x)

def movingForm (a c d : ℂ) (t : ℝ) (f g : PlaneH) : ℂ :=
  ⟪Center.freePlaneIso t f,(movingMask a c d t).act volume (Center.freePlaneIso t g)⟫_ℂ

theorem moving_form_integral (a c d : ℂ) (t : ℝ) (f g : PlaneH) :
    movingForm a c d t f g=
      ∫ x : Plane,(movingValue a c d t x:ℂ)*conj (planeRep f (t,x))*planeRep g (t,x) := by
  rw [movingForm,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Center.freePlaneIso_ae t f,Center.freePlaneIso_ae t g,
    (movingMask a c d t).act_ae (Center.freePlaneIso t g)] with x hf hg hw
  rw [RCLike.inner_apply',hw,hf,hg]
  change conj (planeRep f (t,x))*((movingValue a c d t x:ℂ)*planeRep g (t,x))=_
  ring

theorem moving_form_bound (a c d : ℂ) (t : ℝ) (f g : PlaneH) :
    ‖movingForm a c d t f g‖≤‖f‖*‖g‖ := by
  unfold movingForm
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((movingMask a c d t).act_le _) (norm_nonneg _)).trans_eq ?_
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map]

theorem moving_form_measurable (a c d : ℂ) (f g : PlaneH) :
    AEStronglyMeasurable (fun t => movingForm a c d t f g) volume := by
  have hm : Measurable (fun z : ℝ × Plane =>
      (movingValue a c d z.1 z.2:ℂ)*conj (planeRep f z)*planeRep g z) :=
    (((moving_value_measurable a c d).complex_ofReal).mul
      (Complex.continuous_conj.measurable.comp (planeRep_measurable f))).mul
        (planeRep_measurable g)
  simpa only [moving_form_integral] using hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

theorem moving_form_continuous (a c d : ℂ) (t : ℝ) :
    Continuous (fun z : PlaneH × PlaneH => movingForm a c d t z.1 z.2) := by
  unfold movingForm
  fun_prop

theorem moving_time_integrable {a : ℂ} (ha : 0<a.re) (c d : ℂ) (f g : PlaneH) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ)*movingForm a c d t f g) := by
  apply ((OscTime.μ_integrable ha).mul_const (‖f‖*‖g‖)).mono'
  · exact (OscTime.μ_cont ha).measurable.complex_ofReal.aestronglyMeasurable.mul
      (moving_form_measurable a c d f g)
  · filter_upwards with t
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (OscTime.μ_pos ha t).le]
    exact mul_le_mul_of_nonneg_left (moving_form_bound a c d t f g) (OscTime.μ_pos ha t).le

def movingMean (a c d : ℂ) (f : PlaneH) : ℝ :=
  (5/3:ℝ)*∫ t : ℝ,OscTime.μ a t*(movingForm a c d t f f).re

theorem moving_mean_integral (a c d : ℂ) (f : PlaneH) :
    movingMean a c d f=(5/3:ℝ)*∫ t : ℝ,OscTime.μ a t*
      (∫ x : Plane,movingValue a c d t x*‖planeRep f (t,x)‖^2) := by
  unfold movingMean
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  rw [moving_form_integral]
  have he : (fun x : Plane => (movingValue a c d t x:ℂ)*
      conj (planeRep f (t,x))*planeRep f (t,x))=
      (fun x => ((movingValue a c d t x*‖planeRep f (t,x)‖^2:ℝ):ℂ)) := by
    funext x
    rw [mul_assoc,Complex.conj_mul',←Complex.ofReal_pow,←Complex.ofReal_mul]
  rw [he,integral_complex_ofReal,Complex.ofReal_re]

theorem moving_mean_tendsto {a : ℂ} (ha : 0<a.re) (c d : ℂ)
    (f : ℕ → PlaneH) (g : PlaneH) (hfg : Tendsto f atTop (𝓝 g))
    (M : ℝ) (hM : 0≤M) (hb : ∀ N,‖f N‖≤M) :
    Tendsto (fun N => movingMean a c d (f N)) atTop (𝓝 (movingMean a c d g)) := by
  have ht : Tendsto (fun N => ∫ t : ℝ,(OscTime.μ a t:ℂ)*movingForm a c d t (f N) (f N))
      atTop (𝓝 (∫ t : ℝ,(OscTime.μ a t:ℂ)*movingForm a c d t g g)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => OscTime.μ a t*(M*M))
    · intro N
      exact (moving_time_integrable ha c d (f N) (f N)).aestronglyMeasurable
    · exact (OscTime.μ_integrable ha).mul_const _
    · intro N
      filter_upwards with t
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (OscTime.μ_pos ha t).le]
      apply mul_le_mul_of_nonneg_left _ (OscTime.μ_pos ha t).le
      exact (moving_form_bound a c d t _ _).trans
        (mul_le_mul (hb N) (hb N) (norm_nonneg _) hM)
    · filter_upwards with t
      exact (((moving_form_continuous a c d t).tendsto (g,g)).comp
        (hfg.prodMk_nhds hfg)).const_mul (OscTime.μ a t:ℂ)
  have hr := (Complex.continuous_re.tendsto _).comp ht
  have hi (f : PlaneH) :
      (∫ t : ℝ,(OscTime.μ a t:ℂ)*movingForm a c d t f f).re=
        ∫ t : ℝ,OscTime.μ a t*(movingForm a c d t f f).re := by
    have he := Complex.reCLM.integral_comp_comm (moving_time_integrable ha c d f f)
    change (∫ t : ℝ,((OscTime.μ a t:ℂ)*movingForm a c d t f f).re)=
      (∫ t : ℝ,(OscTime.μ a t:ℂ)*movingForm a c d t f f).re at he
    rw [←he]
    apply integral_congr_ae
    filter_upwards with t
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change Tendsto (fun N => (∫ t : ℝ,(OscTime.μ a t:ℂ)*movingForm a c d t (f N) (f N)).re)
    atTop (𝓝 (∫ t : ℝ,(OscTime.μ a t:ℂ)*movingForm a c d t g g).re) at hr
  simp only [hi] at hr
  exact hr.const_mul (5/3:ℝ)

end Strichartz.SpectralNextPlaneLimit
