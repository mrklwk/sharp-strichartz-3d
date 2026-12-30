module

public import Strichartz.GroundPositiveFrequency29
import all Strichartz.GroundPositiveFrequency29
public import Strichartz.GroundHalfFactor29
import all Strichartz.GroundHalfFactor29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact time Parseval and the real-part half-factor for an absolutely
convergent oscillator series. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.OscTime
set_option maxHeartbeats 1200000

theorem positive_series_parseval {a : ℂ} (ha : 0<a.re)
    (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖))
    (F : ℝ → ℂ) (hF : ∀ t, HasSum (fun n => c n*ρ a t^n) (F t)) :
    (∫ t : ℝ, μ a t*‖F t‖^2)=∑' n,‖c n‖^2 := by
  let b : ℕ × ℕ → ℝ := fun n => ‖c n.1‖*‖c n.2‖
  let G : ℕ × ℕ → ℝ → ℂ := fun n t =>
    (c n.1*conj (c n.2))*((μ a t:ℂ)*(ρ a t^n.1*conj (ρ a t)^n.2))
  have hb : Summable b := hc.mul_of_nonneg hc (fun n => norm_nonneg _) (fun n => norm_nonneg _)
  have ht (t : ℝ) : HasSum (fun n => G n t) ((μ a t:ℂ)*(F t*conj (F t))) := by
    have hc' : Summable (fun n => ‖c n*ρ a t^n‖) := by
      simpa only [norm_mul,Complex.norm_pow,ρ_norm ha,one_pow,mul_one] using hc
    have hc'' : Summable (fun n => ‖conj (c n*ρ a t^n)‖) := by
      simpa only [Complex.norm_conj] using hc'
    have hp : Summable (fun n : ℕ × ℕ => (c n.1*ρ a t^n.1)*conj (c n.2*ρ a t^n.2)) :=
      summable_mul_of_summable_norm (f:=fun n : ℕ => c n*ρ a t^n)
        (g:=fun n : ℕ => conj (c n*ρ a t^n)) hc' hc''
    have hh := ((hF t).mul (Complex.hasSum_conj'.mpr (hF t)) hp).mul_left (μ a t:ℂ)
    convert hh using 1
    ext n
    simp only [G,map_mul,map_pow]
    ring
  have hi (n : ℕ × ℕ) : Integrable (fun t => (μ a t:ℂ)*(ρ a t^n.1*conj (ρ a t)^n.2)) := by
    apply (μ_integrable ha).mono' (Continuous.aestronglyMeasurable (by
      have h₁ := μ_cont ha
      have h₂ := ρ_cont ha
      fun_prop))
    filter_upwards with t
    simp [norm_mul,Complex.norm_pow,ρ_norm ha,Real.norm_of_nonneg (μ_pos ha t).le]
  have hs : HasSum (fun n => ∫ t, G n t) (∫ t, (μ a t:ℂ)*(F t*conj (F t))) := by
    refine hasSum_integral_of_dominated_convergence (F:=G) (fun n t => b n*μ a t)
      (fun n => ((hi n).const_mul _).aestronglyMeasurable)
      ?_ (.of_forall fun t => hb.mul_right (μ a t)) ?_ (.of_forall ht)
    · intro n
      filter_upwards with t
      simp only [G,b,norm_mul,Complex.norm_pow,Complex.norm_conj,ρ_norm ha,one_pow,mul_one,
        Complex.norm_real,Real.norm_of_nonneg (μ_pos ha t).le,le_refl]
    · simpa only [tsum_mul_right] using (μ_integrable ha).const_mul (∑' n,b n)
  have he (n : ℕ × ℕ) : (∫ t, G n t)=
      if n.1=n.2 then (↑(‖c n.1‖^2):ℂ) else 0 := by
    dsimp only [G]
    erw [MeasureTheory.integral_const_mul,moment ha]
    by_cases hn : n.1=n.2
    · simp [hn,Complex.mul_conj',Complex.ofReal_pow]
    · simp only [if_neg hn,mul_zero]
  simp_rw [he] at hs
  have hinj : Function.Injective (fun n : ℕ => (n,n)) := fun i j h => congrArg Prod.fst h
  have hz : ∀ k : ℕ × ℕ,k∉Set.range (fun n : ℕ => (n,n)) →
      (if k.1=k.2 then (↑(‖c k.1‖^2):ℂ) else 0)=0 := by
    intro k hk
    exact if_neg (fun h => hk ⟨k.1,Prod.ext rfl h⟩)
  have hd := (hinj.hasSum_iff hz).mpr hs
  have hr := Complex.hasSum_re hd
  have hie : (∫ t, (μ a t:ℂ)*(F t*conj (F t))).re=(∫ t,μ a t*‖F t‖^2) := by
    simp only [Complex.mul_conj',←Complex.ofReal_pow,←Complex.ofReal_mul]
    rw [integral_complex_ofReal,Complex.ofReal_re]
  simp only [Complex.ofReal_re,hie] at hr
  refine hr.tsum_eq.symm.trans (tsum_congr fun n => ?_)
  change (if n=n then (↑(‖c n‖^2):ℂ) else 0).re=‖c n‖^2
  rw [if_pos rfl,Complex.ofReal_re]

theorem positive_series_real_parseval {a : ℂ} (ha : 0<a.re)
    (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖)) (h0 : c 0=0)
    (F : ℝ → ℂ) (hF : ∀ t, HasSum (fun n => c n*ρ a t^n) (F t)) :
    Integrable (fun t : ℝ => μ a t*(F t).re^2) ∧
    (∫ t : ℝ, μ a t*(F t).re^2)=(1/2:ℝ)*(∑' n,‖c n‖^2) := by
  have hFm := positive_series_measurable ha c F hF
  have hn := positive_series_norm_sq_integrable ha c hc F hF
  have hi : Integrable (fun t : ℝ => (μ a t:ℂ)*(F t)^2) := by
    apply hn.mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (μ_cont ha).aestronglyMeasurable).mul (hFm.pow 2))
    filter_upwards with t
    change ‖(μ a t:ℂ)*(F t)^2‖≤μ a t*‖F t‖^2
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (μ_pos ha t).le,Complex.norm_pow]
  have hz : (∫ t : ℝ, μ a t*((F t)^2).re)=0 := by
    have hh := integral_re hi
    change (∫ t : ℝ, ((μ a t:ℂ)*(F t)^2).re)=
      (∫ t : ℝ, (μ a t:ℂ)*(F t)^2).re at hh
    simpa only [Complex.re_ofReal_mul,
      positive_series_square_mean_zero ha c hc h0 F hF,Complex.zero_re] using hh
  have h := LineVariation.weighted_real_square_half hFm
    (μ_cont ha).aestronglyMeasurable (fun t => (μ_pos ha t).le) hn hz
  rw [positive_series_parseval ha c hc F hF] at h
  exact h

end Strichartz.Free.Gauss.OscTime
