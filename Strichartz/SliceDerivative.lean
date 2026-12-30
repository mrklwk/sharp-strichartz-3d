module

public import Mathlib.Analysis.Calculus.ParametricIntegral
import all Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import all Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
import all Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import all Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import all Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Integration in the second coordinate preserves compact support and C¹.
The proof uses a single integrable bound from the projection of the
support of the first partial derivative. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Strichartz.Slice
variable {f : ℝ × ℝ → ℝ}

theorem partial_continuous (hf : ContDiff ℝ 1 f) (w : ℝ × ℝ) :
    Continuous (fun z => (fderiv ℝ f z) w) :=
  (contDiff_one_iff_fderiv.mp hf).2.clm_apply continuous_const

theorem partial_compact (hs : HasCompactSupport f) (w : ℝ × ℝ) :
    HasCompactSupport (fun z => (fderiv ℝ f z) w) :=
  hs.fderiv_apply ℝ w

theorem horizontal_deriv (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun t => f (t,y)) ((fderiv ℝ f (x,y)) (1,0)) x :=
  ((hf.differentiable one_ne_zero (x,y)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

theorem vertical_deriv (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun t => f (x,t)) ((fderiv ℝ f (x,y)) (0,1)) y :=
  ((hf.differentiable one_ne_zero (x,y)).hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

private theorem outside (x y : ℝ) (hy : y ∉ Prod.snd '' tsupport f) : f (x,y) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy ⟨(x,y),h,rfl⟩

theorem section_compact (hs : HasCompactSupport f) (x : ℝ) :
    HasCompactSupport (fun y => f (x,y)) :=
  HasCompactSupport.intro (hs.isCompact.image continuous_snd) (outside x)

theorem section_integrable (hf : Continuous f) (hs : HasCompactSupport f) (x : ℝ) :
    Integrable (fun y => f (x,y)) :=
  (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (section_compact hs x)

theorem marginal_compact (hs : HasCompactSupport f) :
    HasCompactSupport (fun x => ∫ y, f (x,y)) := by
  refine HasCompactSupport.intro (hs.isCompact.image continuous_fst) fun x hx => ?_
  have h (y : ℝ) : f (x,y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x,y),h,rfl⟩
  simp [h]

theorem marginal_continuous (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous (fun x => ∫ y, f (x,y)) := by
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (f := fun x y => f (x,y))
    (hs.isCompact.image continuous_snd) hf.continuousOn (fun x y _ => outside x y)

theorem bound (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ x y, ‖f (x,y)‖ ≤ g y := by
  obtain ⟨C,hC⟩ := hs.isCompact.exists_bound_of_continuousOn hf.continuousOn
  let K := Prod.snd '' tsupport f
  have hK : IsCompact K := hs.isCompact.image continuous_snd
  refine ⟨K.indicator (fun _ => |C|),
    (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet,?_⟩
  intro x y
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]
    by_cases hx : (x,y) ∈ tsupport f
    · exact (hC _ hx).trans (le_abs_self _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact abs_nonneg _
  · rw [indicator_of_notMem hy,outside x y hy,norm_zero]

theorem marginal_hasDerivAt (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, f (t,y)) (∫ y, (fderiv ℝ f (x,y)) (1,0)) x := by
  have hd := partial_continuous hf (1,0)
  have hk := partial_compact hs (1,0)
  obtain ⟨g,hg,hb⟩ := bound hd hk
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t y => f (t,y))
    (F' := fun t y => (fderiv ℝ f (t,y)) (1,0)) (s := univ) univ_mem
    (Eventually.of_forall fun t => (section_integrable hf.continuous hs t).aestronglyMeasurable)
    (section_integrable hf.continuous hs x) (section_integrable hd hk x).aestronglyMeasurable
    (Eventually.of_forall fun y t _ => hb t y) hg
    (Eventually.of_forall fun y t _ => horizontal_deriv hf t y)).2

theorem marginal_deriv (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (x : ℝ) :
    deriv (fun t => ∫ y, f (t,y)) x = ∫ y, (fderiv ℝ f (x,y)) (1,0) :=
  (marginal_hasDerivAt hf hs x).deriv

theorem marginal_contDiff (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ContDiff ℝ 1 (fun x => ∫ y, f (x,y)) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (marginal_hasDerivAt hf hs x).differentiableAt,?_⟩
  rw [funext (marginal_deriv hf hs)]
  exact marginal_continuous (partial_continuous hf (1,0)) (partial_compact hs (1,0))

end Strichartz.Slice
