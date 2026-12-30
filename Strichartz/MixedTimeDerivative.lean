module

public import Strichartz.MixedSpatialDerivative
import all Strichartz.MixedSpatialDerivative
public import Mathlib.MeasureTheory.Integral.Prod
import all Mathlib.MeasureTheory.Integral.Prod

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Differentiation of the complete L^5_t L^(10/3)_x moment.
The hypotheses are integrability conditions, with no derivative or sharp
estimate assumed. -/
noncomputable section
open MeasureTheory Real Filter Topology
namespace Strichartz.MixedDerivative
set_option maxHeartbeats 1400000
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
variable {μ : Measure T} {ν : Measure X} [SFinite ν]

def sectionMass (f g : T × X → ℂ) (r : ℝ) (t : T) :=
  spatial (μ:=ν) (fun x => f (t,x)) (fun x => g (t,x)) r

def sectionSlope (f g : T × X → ℂ) (r : ℝ) (t : T) :=
  ∫ x, slope (f (t,x)+r • g (t,x)) (g (t,x)) ∂ν

def sectionEnvelope (f g : T × X → ℂ) (t : T) :=
  ∫ x, envelope (fun x => f (t,x)) (fun x => g (t,x)) x ∂ν

def mixed (f g : T × X → ℂ) (r : ℝ) :=
  ∫ t, (sectionMass (ν:=ν) f g r t)^(3/2:ℝ) ∂μ

theorem sectionMass_measurable {f g : T × X → ℂ}
    (hf : Measurable f) (hg : Measurable g) (r : ℝ) :
    Measurable (sectionMass (ν:=ν) f g r) :=
  (((hf.add (hg.const_smul r)).norm.pow_const (10/3:ℝ)).stronglyMeasurable.integral_prod_right').measurable

theorem sectionSlope_measurable {f g : T × X → ℂ}
    (hf : Measurable f) (hg : Measurable g) (r : ℝ) :
    Measurable (sectionSlope (ν:=ν) f g r) :=
  ((slope_measurable (hf.add (hg.const_smul r)) hg).stronglyMeasurable.integral_prod_right').measurable

theorem sectionEnvelope_measurable {f g : T × X → ℂ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (sectionEnvelope (ν:=ν) f g) :=
  ((envelope_measurable hf hg).stronglyMeasurable.integral_prod_right').measurable

theorem spatial_bounds {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (he : Integrable (envelope f g) ν) {r : ℝ} (hr : |r| ≤ 1) :
    0 ≤ spatial (μ:=ν) f g r ∧
    spatial (μ:=ν) f g r ≤ ∫ x, envelope f g x ∂ν ∧
    ‖∫ x, slope (f x+r • g x) (g x) ∂ν‖ ≤ (10/3:ℝ)*∫ x, envelope f g x ∂ν := by
  refine ⟨integral_nonneg (fun x => by positivity),?_,?_⟩
  · exact integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) he
      (ae_of_all _ fun x => affine_power_le (f x) (g x) hr)
  · calc
      ‖∫ x, slope (f x+r • g x) (g x) ∂ν‖ ≤ ∫ x, ‖slope (f x+r • g x) (g x)‖ ∂ν :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, (10/3:ℝ)*envelope f g x ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (he.const_mul _)
          (ae_of_all _ fun x => slope_bound (f x) (g x) hr)
      _ = _ := integral_const_mul _ _

theorem outer_derivative_bound {A D B : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hAD : A ≤ D) (hB : ‖B‖ ≤ (10/3:ℝ)*D) :
    ‖(3/2:ℝ)*A^(1/2:ℝ)*B‖ ≤ 5*D^(3/2:ℝ) := by
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤3/2),
    Real.norm_of_nonneg (Real.rpow_nonneg hA _)]
  calc
    (3/2:ℝ)*A^(1/2:ℝ)*‖B‖ ≤ (3/2:ℝ)*D^(1/2:ℝ)*((10/3:ℝ)*D) := by gcongr
    _ = 5*(D^(1/2:ℝ)*D) := by ring
    _ = 5*D^(3/2:ℝ) := by
      rw [← Real.rpow_add_one' hD (by norm_num : (1/2:ℝ)+1 ≠ 0)]
      norm_num

theorem mixed_deriv_zero {f g : T × X → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ᵐ t ∂μ, Integrable (envelope (fun x => f (t,x)) (fun x => g (t,x))) ν)
    (hE : Integrable (fun t => (sectionEnvelope (ν:=ν) f g t)^(3/2:ℝ)) μ) :
    Integrable (fun t => (3/2:ℝ)*(sectionMass (ν:=ν) f g 0 t)^(1/2:ℝ)*
      sectionSlope (ν:=ν) f g 0 t) μ ∧
    HasDerivAt (mixed (μ:=μ) (ν:=ν) f g)
      (∫ t, (3/2:ℝ)*(sectionMass (ν:=ν) f g 0 t)^(1/2:ℝ)*
        sectionSlope (ν:=ν) f g 0 t ∂μ) 0 := by
  have hm (r : ℝ) := sectionMass_measurable (ν:=ν) hf hg r
  have hs (r : ℝ) := sectionSlope_measurable (ν:=ν) hf hg r
  have hD (t : T) : 0 ≤ sectionEnvelope (ν:=ν) f g t :=
    integral_nonneg fun x => by unfold envelope; positivity
  have hi : Integrable (fun t => (sectionMass (ν:=ν) f g 0 t)^(3/2:ℝ)) μ := by
    refine hE.mono' ((hm 0).pow_const (3/2:ℝ)).aestronglyMeasurable ?_
    filter_upwards [he] with t ht
    have hh := spatial_bounds (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left) ht
      (r:=0) (by norm_num)
    have hn : 0 ≤ sectionMass (ν:=ν) f g 0 t := hh.1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
    exact Real.rpow_le_rpow hh.1 hh.2.1 (by norm_num)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀:=(0:ℝ)) (s:=Set.Ioo (-1) 1) (F:=fun (r:ℝ) (t:T) => (sectionMass (ν:=ν) f g r t)^(3/2:ℝ))
    (F':=fun r t => (3/2:ℝ)*(sectionMass (ν:=ν) f g r t)^(1/2:ℝ)*sectionSlope (ν:=ν) f g r t)
    (bound:=fun t => 5*(sectionEnvelope (ν:=ν) f g t)^(3/2:ℝ))
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun r => ((hm r).pow_const (3/2:ℝ)).aestronglyMeasurable)
    hi ((measurable_const.mul ((hm 0).pow_const (1/2:ℝ))).mul (hs 0)).aestronglyMeasurable
    ?_ (hE.const_mul 5) ?_
  · filter_upwards [he] with t ht r hr
    have hh := spatial_bounds (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left) ht
      (r:=r) (by rw [abs_le]; constructor <;> linarith [hr.1,hr.2])
    exact outer_derivative_bound hh.1 (hD t) hh.2.1 hh.2.2
  · filter_upwards [he] with t ht r hr
    have hd := (spatial_deriv (hf.comp measurable_prodMk_left)
      (hg.comp measurable_prodMk_left) ht r).2
    change HasDerivAt (fun s => sectionMass (ν:=ν) f g s t)
      (sectionSlope (ν:=ν) f g r t) r at hd
    convert hd.rpow_const (Or.inr (by norm_num : (1:ℝ)≤3/2)) using 1 <;> norm_num only
    ring

end Strichartz.MixedDerivative
