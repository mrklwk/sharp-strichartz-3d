module

public import Strichartz.GroundSourceMoments29
import all Strichartz.GroundSourceMoments29
public import Strichartz.GroundVariance29
import all Strichartz.GroundVariance29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The source inequality from the primitive spectral moments. The
quadratic mean, variance, lower bound, and integrability are all derived. -/
noncomputable section
open MeasureTheory
namespace Strichartz.LineVariation

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {μ : Measure T} {ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def linearMoment (ν : Measure X) (Y : T × X → ℂ) (t : T) : ℝ :=
  7/3*(∫ x, (Y (t,x)).re ∂ν)
def secondMoment (ν : Measure X) (Y : T × X → ℂ) (t : T) : ℝ :=
  ∫ x, ‖Y (t,x)‖^2 ∂ν
def squareMoment (ν : Measure X) (Y : T × X → ℂ) (t : T) : ℝ :=
  ∫ x, ((Y (t,x))^2).re ∂ν

theorem source_from_spectral_moments {Y : T × X → ℂ} {s v : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1/3) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hY : Measurable Y)
    (h₂ : ∀ t, Integrable (fun x => ‖Y (t,x)‖^2) ν)
    (hp : ∀ t, Integrable (fun x => ‖Y (t,x)‖^(10/3:ℝ)) ν)
    (hR₂ : Integrable (fun t => (secondMoment ν Y t)^2) μ)
    (hA : Integrable (fun t => (∫ x, ‖Y (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ)) μ)
    (hmean : (∫ t, secondMoment ν Y t ∂μ) ≤ 9/25-19/500*v^2)
    (hsecond : (∫ t, (secondMoment ν Y t)^2 ∂μ) ≤ 3/10)
    (hhigh : (∫ t, (∫ x, ‖Y (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤ 21/20)
    (hLinf : ∀ t, |linearMoment ν Y t| ≤ 41/100)
    (hL0 : (∫ t, linearMoment ν Y t ∂μ)=0)
    (hC0 : (∫ t, squareMoment ν Y t ∂μ)=0)
    (hL₂ : (∫ t, (linearMoment ν Y t)^2 ∂μ)≤(229/1000*v)^2)
    (hC₂ : (∫ t, (squareMoment ν Y t)^2 ∂μ)≤3/20) :
    (∫ t, (max (∫ x, sourceIntegrand s (Y (t,x)) ∂ν) 0)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤
      Strichartz.Free.LineScalar.R s := by
  let L := linearMoment ν Y
  let R := secondMoment ν Y
  let C := squareMoment ν Y
  let B := fun t => spatialQuadratic ν s (fun x => Y (t,x))
  have hLm : AEStronglyMeasurable L μ := by
    exact ((Complex.continuous_re.measurable.comp hY).stronglyMeasurable.integral_prod_right'
      (ν:=ν)).const_mul (7/3) |>.aestronglyMeasurable
  have hRm : AEStronglyMeasurable R μ :=
    (hY.norm.pow_const 2).stronglyMeasurable.integral_prod_right' (ν:=ν) |>.aestronglyMeasurable
  have hCm : AEStronglyMeasurable C μ :=
    (Complex.continuous_re.measurable.comp (hY.pow_const 2)).stronglyMeasurable.integral_prod_right'
      (ν:=ν) |>.aestronglyMeasurable
  have hL : MemLp L 2 μ := (memLp_const (41/100:ℝ)).mono' hLm (.of_forall fun t => by
    simpa only [Real.norm_eq_abs] using hLinf t)
  have hR : MemLp R 2 μ := memLp_two hRm hR₂
  have hC : MemLp C 2 μ := by
    apply hR.mono' hCm
    refine .of_forall fun t => ?_
    apply norm_integral_le_of_norm_le (h₂ t)
    exact .of_forall fun x => by
      change |((Y (t,x))^2).re| ≤ ‖Y (t,x)‖^2
      have h := Complex.abs_re_le_norm ((Y (t,x))^2)
      rw [norm_pow] at h
      exact h
  have hB : MemLp B 2 μ :=
    ((memLp_const (1:ℝ)).add (hL.const_mul (Real.sqrt s))).add
      (((hR.const_mul (10/9)).add (hC.const_mul (4/9))).const_mul s)
  have hBi : Integrable B μ := hB.integrable (by norm_num)
  have hBi₂ : Integrable (fun t => (B t)^2) μ := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
      using hB.integrable_norm_rpow (by norm_num) (by finiteness)
  have hE : (∫ t, B t ∂μ)=1+10/9*s*(∫ t, R t ∂μ) := by
    have hiL := hL.integrable (by norm_num : (1:ENNReal)≤2)
    have hiR := hR.integrable (by norm_num : (1:ENNReal)≤2)
    have hiC := hC.integrable (by norm_num : (1:ENNReal)≤2)
    change (∫ t, 1+Real.sqrt s*L t+s*(10/9*R t+4/9*C t) ∂μ)=_
    erw [integral_add ((integrable_const (1:ℝ)).add (hiL.const_mul (Real.sqrt s)))
      (((hiR.const_mul (10/9)).add (hiC.const_mul (4/9))).const_mul s),
      integral_add (integrable_const (1:ℝ)) (hiL.const_mul (Real.sqrt s))]
    simp only [integral_const,probReal_univ,smul_eq_mul,one_mul,integral_const_mul]
    erw [integral_add (hiR.const_mul (10/9)) (hiC.const_mul (4/9))]
    simp only [integral_const_mul]
    change 1+Real.sqrt s*(∫ t, linearMoment ν Y t ∂μ)+
      s*(10/9*(∫ t, R t ∂μ)+4/9*(∫ t, squareMoment ν Y t ∂μ))=_
    rw [hL0,hC0]
    ring
  have hvar := quadratic_variance hL hR hC hs hv hL0 hC0 hL₂ hsecond hC₂
  exact source_of_weighted_moments hs hs' hY h₂ hp hR₂ hA hsecond hhigh
    (fun t => (abs_le.mp (hLinf t)).1) hBi hBi₂
    (integral_nonneg fun t => integral_nonneg fun x => sq_nonneg _) hv hv' hmean hE hvar

end Strichartz.LineVariation
