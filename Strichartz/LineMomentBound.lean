module

public import Strichartz.LineVariance
import all Strichartz.LineVariance

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Eliminating the mean and even-degree mass in the variance estimate.
All coefficient comparisons are rational inequalities. -/
noncomputable section
namespace Strichartz.LineVariation

private theorem root_mean {M : ℝ} (hM' : M ≤ 9/25) :
    10/9*Real.sqrt (3/10-M^2)+4/9*Real.sqrt (3/20) ≤ 79/125+(9/25-M) := by
  have hd : 0 ≤ 9/25-M := sub_nonneg.mpr hM'
  have hr : Real.sqrt (3/10-M^2) ≤ 258/625+9/10*(9/25-M) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [sq_nonneg (9/25-M),hd]
  have hs : Real.sqrt (3/20) ≤ 3873/10000 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  linarith only [hr,hs]

private theorem complete_square (v r : ℝ) :
    7/25*(229/1000*v+67/100*r)^2-19/450*v^2 ≤ 97/500*r^2 := by
  linarith only [sq_nonneg ((19/450-7/25*(229/1000)^2)*v-
    (7/25*(229/1000)*(67/100))*r),sq_nonneg r]

/-- The bracket multiplying s in the averaged derivative is at most
2/5 + 97s/500. This argument is valid throughout 0 ≤ s ≤ 1. -/
theorem mean_variance_bound {M v s : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hmean : M ≤ 9/25-19/500*v^2) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    10/9*M+7/25*(229/1000*v+Real.sqrt s*
      (10/9*Real.sqrt (3/10-M^2)+4/9*Real.sqrt (3/20)))^2 ≤ 2/5+97/500*s := by
  let D := 9/25-M
  let D₀ := 19/500*v^2
  let r := Real.sqrt s
  let a := 229/1000*v+r*(79/125+D)
  let a₀ := 229/1000*v+r*(79/125+D₀)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r ≤ 1 := Real.sqrt_le_one.mpr hs'
  have hr₂ : r^2 = s := Real.sq_sqrt hs
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hD : D₀ ≤ D := by dsimp [D,D₀]; linarith only [hmean]
  have hD' : D ≤ 9/25 := by dsimp [D]; linarith only [hM]
  have hM' : M ≤ 9/25 := by dsimp [D₀] at hD₀; linarith only [hmean,hD₀]
  have hroot := root_mean hM'
  have ha : 0 ≤ a := by dsimp [a]; have := hD₀.trans hD; positivity
  have ha₀ : 0 ≤ a₀ := by dsimp [a₀]; positivity
  have haa : a₀ ≤ a := by dsimp [a,a₀]; nlinarith only [mul_le_mul_of_nonneg_left hD hr]
  have ha' : a ≤ 5/4 := by
    have hDn := hD₀.trans hD
    have h := mul_le_mul hr' (add_le_add_right hD' (79/125))
      (by positivity : 0 ≤ 79/125+D) (by norm_num : (0:ℝ) ≤ 1)
    dsimp [a]
    linarith only [h,hv']
  have hab : 7/25*r*(a+a₀) ≤ 10/9 := by
    have hsum : a+a₀ ≤ 5/2 := by linarith only [haa,ha']
    have h := mul_le_mul hr' hsum (by positivity) (by norm_num : (0:ℝ) ≤ 1)
    linarith only [h]
  have hmono : 7/25*a^2-10/9*D ≤ 7/25*a₀^2-10/9*D₀ := by
    have h := mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hab)
    have he : a-a₀ = r*(D-D₀) := by dsimp [a,a₀]; ring
    have he' := congrArg (fun x : ℝ => x*(a+a₀)) he
    nlinarith only [h,he']
  have hv₂ : D₀ ≤ 19/500 := by
    dsimp [D₀]
    nlinarith only [pow_le_one₀ hv hv' (n:=2)]
  have hu : a₀ ≤ 229/1000*v+67/100*r := by
    dsimp [a₀]
    nlinarith only [mul_le_mul_of_nonneg_left hv₂ hr]
  have hfinal := complete_square v r
  have hfinal' : 7/25*a₀^2-10/9*D₀ ≤ 97/500*s := by
    dsimp [D₀]
    nlinarith only [pow_le_pow_left₀ ha₀ hu 2,hfinal,hr₂]
  have hlow : 0 ≤ 229/1000*v+Real.sqrt s*
      (10/9*Real.sqrt (3/10-M^2)+4/9*Real.sqrt (3/20)) := by positivity
  have hhigh : 229/1000*v+Real.sqrt s*
      (10/9*Real.sqrt (3/10-M^2)+4/9*Real.sqrt (3/20)) ≤ a := by
    dsimp [a,D,r]
    nlinarith only [mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg s)]
  have hsq := pow_le_pow_left₀ hlow hhigh 2
  dsimp [D] at hmono
  linarith only [hsq,hmono,hfinal']

open MeasureTheory

/-- Averaging the quadratic expression now uses only its mean and variance.
The spectral estimates enter in these two explicitly stated moments. -/
theorem quadratic_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {M v s : ℝ}
    (hX : Integrable X μ) (hX₂ : Integrable (fun t => (X t)^2) μ)
    (hx : ∀ᵐ t ∂μ, 19/25 ≤ X t) (hM : 0 ≤ M) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hmean : M ≤ 9/25-19/500*v^2) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (he : (∫ t, X t ∂μ) = 1+10/9*s*M)
    (hvar : (∫ t, (X t-(∫ z, X z ∂μ))^2 ∂μ) ≤
      s*(229/1000*v+Real.sqrt s*(10/9*Real.sqrt (3/10-M^2)+4/9*Real.sqrt (3/20)))^2) :
    (∫ t, X t*Real.sqrt (X t) ∂μ)^(2/3:ℝ) ≤ 1+s*(2/5+97/500*s) := by
  have hμ : 1 ≤ ∫ t, X t ∂μ := by rw [he]; linarith only [mul_nonneg hs hM]
  have hn := variance_norm hX hX₂ hx hμ
  have hb := mul_le_mul_of_nonneg_left (mean_variance_bound hM hv hv' hmean hs hs') hs
  rw [he] at hn hvar
  nlinarith only [hn,hb,hvar]

end Strichartz.LineVariation
