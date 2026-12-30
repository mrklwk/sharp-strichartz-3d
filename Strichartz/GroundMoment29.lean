module

public import Strichartz.LineMomentBound
import all Strichartz.LineMomentBound
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import all Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Prod
import all Mathlib.MeasureTheory.Integral.Prod

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The cubic error in the ground-state variation: two explicit Hölder
inequalities, with no numerical approximation of a fractional power. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Strichartz.LineVariation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem fourth_holder : Real.HolderConjugate 4 (4/3) := by
  apply Real.holderConjugate_iff.mpr
  norm_num

private theorem memLp_power {f : Ω → ℝ} {a p : ℝ}
    (hf : AEStronglyMeasurable f μ) (hn : ∀ x, 0 ≤ f x)
    (hp : 0 < p) (hi : Integrable (fun x => (f x)^(a*p)) μ) :
    MemLp (fun x => (f x)^a) (ENNReal.ofReal p) μ := by
  apply (integrable_norm_rpow_iff
    (hf.aemeasurable.pow_const a).aestronglyMeasurable
    (by positivity) (by finiteness)).mp
  simpa only [ENNReal.toReal_ofReal hp.le,
    Real.norm_of_nonneg (Real.rpow_nonneg (hn _) _), ← Real.rpow_mul (hn _)] using hi

/-- Hölder in the exact exponents used for the cubic error. -/
theorem integral_quarter_product {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x) :
    (∫ x, (f x)^(1/4:ℝ)*(g x)^(3/4:ℝ) ∂μ) ≤
      (∫ x, f x ∂μ)^(1/4:ℝ)*(∫ x, g x ∂μ)^(3/4:ℝ) := by
  have h₁ := memLp_power (a:=1/4) (p:=4) hf.aestronglyMeasurable hfn
    (by norm_num) (by simpa using hf)
  have h₂ := memLp_power (a:=3/4) (p:=4/3) hg.aestronglyMeasurable hgn
    (by norm_num) (by simpa using hg)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg fourth_holder
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hfn x) _)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hgn x) _) h₁ h₂
  simpa only [← Real.rpow_mul (hfn _), ← Real.rpow_mul (hgn _),
    show (1/4:ℝ)*4=1 by norm_num, show (3/4:ℝ)*(4/3)=1 by norm_num,
    Real.rpow_one, show (1:ℝ)/(4/3)=3/4 by norm_num] using h

theorem integrable_quarter_product {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x) :
    Integrable (fun x => (f x)^(1/4:ℝ)*(g x)^(3/4:ℝ)) μ := by
  letI := fourth_holder.ennrealOfReal
  have h₁ := memLp_power (a:=1/4) (p:=4) hf.aestronglyMeasurable hfn
    (by norm_num) (by simpa using hf)
  have h₂ := memLp_power (a:=3/4) (p:=4/3) hg.aestronglyMeasurable hgn
    (by norm_num) (by simpa using hg)
  exact h₁.integrable_mul h₂

private theorem cubic_power (r : ℝ) (hr : 0 ≤ r) :
    (r^2)^(1/4:ℝ)*(r^(10/3:ℝ))^(3/4:ℝ) = r^3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr, ← Real.rpow_mul hr,
    ← Real.rpow_add_of_nonneg hr (by norm_num) (by norm_num)]
  norm_num

/-- The spatial cubic moment is interpolated between the second and
ten-thirds moments. All integrability follows from those two moments. -/
theorem spatial_cubic {Y : Ω → ℂ}
    (h₂ : Integrable (fun x => ‖Y x‖^2) μ)
    (hp : Integrable (fun x => ‖Y x‖^(10/3:ℝ)) μ) :
    (∫ x, ‖Y x‖^3 ∂μ) ≤
      (∫ x, ‖Y x‖^2 ∂μ)^(1/4:ℝ) *
        (∫ x, ‖Y x‖^(10/3:ℝ) ∂μ)^(3/4:ℝ) := by
  simpa only [cubic_power _ (norm_nonneg _)] using integral_quarter_product h₂ hp
    (fun x => sq_nonneg _) (fun x => Real.rpow_nonneg (norm_nonneg _) _)

theorem spatial_cubic_integrable {Y : Ω → ℂ}
    (h₂ : Integrable (fun x => ‖Y x‖^2) μ)
    (hp : Integrable (fun x => ‖Y x‖^(10/3:ℝ)) μ) :
    Integrable (fun x => ‖Y x‖^3) μ := by
  simpa only [cubic_power _ (norm_nonneg _)] using integrable_quarter_product h₂ hp
    (fun x => sq_nonneg _) (fun x => Real.rpow_nonneg (norm_nonneg _) _)

private theorem three_halves_integrable [IsProbabilityMeasure μ] {R : Ω → ℝ}
    (hR : AEStronglyMeasurable R μ) (hn : ∀ x, 0 ≤ R x)
    (h₂ : Integrable (fun x => (R x)^2) μ) :
    Integrable (fun x => (R x)^(3/2:ℝ)) μ := by
  have hm := memLp_power (a:=1) (p:=2) hR hn (by norm_num)
    (by simpa using h₂)
  have hm' : MemLp R (ENNReal.ofReal (3/2:ℝ)) μ := by
    exact (by simpa using hm : MemLp R (ENNReal.ofReal (2:ℝ)) μ).mono_exponent
      (by norm_num)
  simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3/2),
    Real.norm_of_nonneg (hn _)] using hm'.integrable_norm_rpow (by norm_num) (by finiteness)

/-- Time interpolation supplies integrability of the cubic term from
the second moment of R and the three-halves moment of A. -/
theorem cubic_time_interpolation [IsProbabilityMeasure μ] {K R A : Ω → ℝ}
    (hK : AEStronglyMeasurable K μ) (hR : AEStronglyMeasurable R μ)
    (hKn : ∀ t, 0 ≤ K t) (hRn : ∀ t, 0 ≤ R t) (hAn : ∀ t, 0 ≤ A t)
    (hR₂ : Integrable (fun t => (R t)^2) μ)
    (hA : Integrable (fun t => (A t)^(3/2:ℝ)) μ)
    (hb : ∀ t, K t ≤ (R t)^(1/4:ℝ)*(A t)^(3/4:ℝ)) :
    Integrable (fun t => (K t)^(3/2:ℝ)) μ ∧
    (∫ t, (K t)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤
      (∫ t, (R t)^2 ∂μ)^(1/8:ℝ)*
        ((∫ t, (A t)^(3/2:ℝ) ∂μ)^(2/3:ℝ))^(3/4:ℝ) := by
  have hR' := three_halves_integrable hR hRn hR₂
  have he (t : Ω) : ((R t)^(1/4:ℝ)*(A t)^(3/4:ℝ))^(3/2:ℝ) =
      ((R t)^(3/2:ℝ))^(1/4:ℝ)*((A t)^(3/2:ℝ))^(3/4:ℝ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (hRn t) _) (Real.rpow_nonneg (hAn t) _)]
    simp only [← Real.rpow_mul (hRn t), ← Real.rpow_mul (hAn t)]
    congr 1 <;> congr 1 <;> norm_num
  have hpow (t : Ω) : (K t)^(3/2:ℝ) ≤
      ((R t)^(3/2:ℝ))^(1/4:ℝ)*((A t)^(3/2:ℝ))^(3/4:ℝ) := by
    rw [← he]
    exact Real.rpow_le_rpow (hKn t) (hb t) (by norm_num)
  have hprod := integrable_quarter_product hR' hA
    (fun t => Real.rpow_nonneg (hRn t) _) (fun t => Real.rpow_nonneg (hAn t) _)
  have hKi : Integrable (fun t => (K t)^(3/2:ℝ)) μ := by
    apply hprod.mono' (hK.aemeasurable.pow_const _).aestronglyMeasurable
    exact .of_forall fun t => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hKn t) _)]
      exact hpow t
  refine ⟨hKi, ?_⟩
  have hi := (integral_mono hKi hprod hpow).trans
    (integral_quarter_product hR' hA
      (fun t => Real.rpow_nonneg (hRn t) _) (fun t => Real.rpow_nonneg (hAn t) _))
  have hRbound : (∫ t, (R t)^(3/2:ℝ) ∂μ) ≤
      (∫ t, (R t)^2 ∂μ)^(3/4:ℝ) := by
    have hx (t : Ω) : ((R t)^2)^(3/4:ℝ)=(R t)^(3/2:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hRn t)]
      norm_num
    simpa only [Real.one_rpow, one_mul, hx, integral_const, probReal_univ,
      smul_eq_mul, one_mul] using
      integral_quarter_product (integrable_const (1:ℝ)) hR₂
        (fun _ => zero_le_one) (fun t => sq_nonneg (R t))
  have hn₂ : 0 ≤ ∫ t, (R t)^2 ∂μ := integral_nonneg fun t => sq_nonneg _
  have hnA : 0 ≤ ∫ t, (A t)^(3/2:ℝ) ∂μ :=
    integral_nonneg fun t => Real.rpow_nonneg (hAn t) _
  have hnR : 0 ≤ ∫ t, (R t)^(3/2:ℝ) ∂μ :=
    integral_nonneg fun t => Real.rpow_nonneg (hRn t) _
  have hmul := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hnR hRbound (by norm_num : (0:ℝ)≤1/4))
    (Real.rpow_nonneg hnA (3/4:ℝ))
  have hfinal := Real.rpow_le_rpow
    (integral_nonneg fun t => Real.rpow_nonneg (hKn t) _)
    (hi.trans hmul) (by norm_num : (0:ℝ)≤2/3)
  convert hfinal using 1
  rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg hn₂ _) _) (Real.rpow_nonneg hnA _)]
  simp only [← Real.rpow_mul hn₂, ← Real.rpow_mul hnA]
  congr 1 <;> congr 1 <;> norm_num

/-- An exact rational comparison after taking the eighth power. -/
theorem cubic_constant : (3/10:ℝ)^(1/8:ℝ)*(21/20:ℝ)^(3/4:ℝ) < 9/10 := by
  have he : ((3/10:ℝ)^(1/8:ℝ)*(21/20:ℝ)^(3/4:ℝ))^8 =
      (3/10:ℝ)*(21/20:ℝ)^6 := by
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hn : 0 ≤ (3/10:ℝ)^(1/8:ℝ)*(21/20:ℝ)^(3/4:ℝ) := by positivity
  have ht : ((3/10:ℝ)^(1/8:ℝ)*(21/20:ℝ)^(3/4:ℝ))^8 < (9/10:ℝ)^8 := by
    rw [he]
    norm_num
  exact (pow_lt_pow_iff_left₀ hn (by norm_num) (by decide : 8≠0)).mp ht

/-- The numerical constant 9/10 follows from the two stated moments. -/
theorem cubic_time_bound [IsProbabilityMeasure μ] {K R A : Ω → ℝ}
    (hK : AEStronglyMeasurable K μ) (hR : AEStronglyMeasurable R μ)
    (hKn : ∀ t, 0 ≤ K t) (hRn : ∀ t, 0 ≤ R t) (hAn : ∀ t, 0 ≤ A t)
    (hR₂ : Integrable (fun t => (R t)^2) μ)
    (hA : Integrable (fun t => (A t)^(3/2:ℝ)) μ)
    (hb : ∀ t, K t ≤ (R t)^(1/4:ℝ)*(A t)^(3/4:ℝ))
    (hsecond : (∫ t, (R t)^2 ∂μ) ≤ 3/10)
    (hhigh : (∫ t, (A t)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤ 21/20) :
    Integrable (fun t => (K t)^(3/2:ℝ)) μ ∧
    (∫ t, (K t)^(3/2:ℝ) ∂μ)^(2/3:ℝ) < 9/10 := by
  obtain ⟨hi, hb'⟩ := cubic_time_interpolation hK hR hKn hRn hAn hR₂ hA hb
  refine ⟨hi, (hb'.trans ?_).trans_lt cubic_constant⟩
  exact mul_le_mul
    (Real.rpow_le_rpow (integral_nonneg fun t => sq_nonneg _) hsecond (by norm_num))
    (Real.rpow_le_rpow (Real.rpow_nonneg
      (integral_nonneg fun t => Real.rpow_nonneg (hAn t) _) _) hhigh (by norm_num))
    (Real.rpow_nonneg (Real.rpow_nonneg
      (integral_nonneg fun t => Real.rpow_nonneg (hAn t) _) _) _) (by positivity)

/-- Fully iterated cubic interpolation for a jointly measurable wave.
The only bounds assumed are the weighted second and ten-thirds moments. -/
theorem mixed_cubic_bound {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Y : Ω × X → ℂ}
    (hY : Measurable Y)
    (h₂ : ∀ t, Integrable (fun x => ‖Y (t,x)‖^2) ν)
    (hp : ∀ t, Integrable (fun x => ‖Y (t,x)‖^(10/3:ℝ)) ν)
    (hR₂ : Integrable (fun t => (∫ x, ‖Y (t,x)‖^2 ∂ν)^2) μ)
    (hA : Integrable (fun t => (∫ x, ‖Y (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ)) μ)
    (hsecond : (∫ t, (∫ x, ‖Y (t,x)‖^2 ∂ν)^2 ∂μ) ≤ 3/10)
    (hhigh : (∫ t, (∫ x, ‖Y (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤ 21/20) :
    Integrable (fun t => (∫ x, ‖Y (t,x)‖^3 ∂ν)^(3/2:ℝ)) μ ∧
    (∫ t, (∫ x, ‖Y (t,x)‖^3 ∂ν)^(3/2:ℝ) ∂μ)^(2/3:ℝ) < 9/10 := by
  apply cubic_time_bound
    ((hY.norm.pow_const 3).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    ((hY.norm.pow_const 2).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    (fun t => integral_nonneg fun x => pow_nonneg (norm_nonneg _) _)
    (fun t => integral_nonneg fun x => sq_nonneg _)
    (fun t => integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
    hR₂ hA (fun t => spatial_cubic (h₂ t) (hp t)) hsecond hhigh

end Strichartz.LineVariation
