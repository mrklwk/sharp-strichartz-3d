module

public import Strichartz.CenterSlices
import all Strichartz.CenterSlices
public import Strichartz.ArcParam
import all Strichartz.ArcParam

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Time-dependent weights for the centered estimate

The set I can be any measurable subset of free time. The two subtracted
terms keep the planar mass on I and both line masses on its complement.
All masses use free coordinates. The tenth moment is normalized by the Gaussian value.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate Classical
namespace Strichartz.Free
open Lens Variational SmoothMax Extract
namespace Center

variable (cₐ : Coefficients) (hcₐ : cₐ.Valid)
include hcₐ

theorem arc_coeff_point {q₀ q₁ p x M N S : ℝ} (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (h : ∀ q : ℝ, 0 < q → 3*S ≤ C*((2*cₐ.c₁)*q*p + (2*cₐ.c₂)*q*x +
      cₐ.c₃/q^2*M + cₐ.c₄/q^2*(2*√3*N))) (i : Prop) :
    3*S ≤ scale*(q₁*((2*cₐ.c₁)*p + (2*cₐ.c₂)*x) +
      lineRate q₀*(cₐ.c₃*M + cₐ.c₄*(805/1000)*(N/constant)) -
      (q₁-q₀)*(if i then (2*cₐ.c₁)*p else 0) -
      (lineRate q₀-lineRate q₁)*
        (if ¬ i then cₐ.c₃*M + cₐ.c₄*(805/1000)*(N/constant) else 0)) := by
  have hk := law.value_pos
  have h₁₀ := hcₐ.c₁_pos
  have h₂₀ := hcₐ.c₂_nonneg
  have h₃₀ := hcₐ.c₃_pos
  have h₄₀ := hcₐ.c₄_nonneg
  have hs : 0 < scale := by unfold scale; positivity
  have hq₁ := hq₀.trans_le hq
  have he (q : ℝ) (hw : 0 < q) : 3*S ≤ scale*(q*((2*cₐ.c₁)*p + (2*cₐ.c₂)*x) +
      lineRate q*(cₐ.c₃*M + cₐ.c₄*(805/1000)*(N/constant))) := by
    have h₁ : C*(2*√3)*N ≤ scale*(805/1000)*(N/constant) := by
      have hratio : 1 ≤ value J/constant := (le_div_iff₀ constant_pos).mpr (by
        simpa using gaussian_le_value)
      have hbase := mul_le_mul_of_nonneg_right C_line_le hn
      have hg := mul_le_mul_of_nonneg_right hratio
        (show 0 ≤ 112867/100000*(805/1000)*N by positivity)
      calc
        _ ≤ 112867/100000*(805/1000)*N := hbase
        _ ≤ (value J/constant)*(112867/100000*(805/1000)*N) := by
          simpa only [one_mul] using hg
        _ = _ := by unfold scale; ring
    have h₂ : C ≤ scale := C_le
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (2*cₐ.c₁)*q*p + (2*cₐ.c₂)*q*x +
      cₐ.c₃/q^2*M by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ cₐ.c₄/q^2 by positivity)
    have h₅ := h q hw
    unfold lineRate
    simp only [div_eq_mul_inv,inv_pow] at h₃ h₄ h₅ ⊢
    nlinarith only [h₃,h₄,h₅]
  by_cases hi : i
  · simp only [hi,↓reduceIte,not_true_eq_false]
    nlinarith only [he q₀ hq₀,
      mul_nonneg (mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hq)) h₂₀) hx]
  · simp only [hi,↓reduceIte,not_false_eq_true]
    nlinarith only [he q₁ hq₁]

theorem arc_coeff_integral {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    {P X M N S : ℝ → ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    (hp : Integrable P) (hx : Integrable X) (hm : Integrable M) (hn : Integrable N)
    (hs : Integrable S)
    (he : ∀ᵐ t ∂volume, 0 ≤ P t ∧ 0 ≤ X t ∧ 0 ≤ M t ∧ 0 ≤ N t ∧
        ∀ q : ℝ, 0 < q → 3*S t ≤ C*((2*cₐ.c₁)*q*P t + (2*cₐ.c₂)*q*X t +
          cₐ.c₃/q^2*M t + cₐ.c₄/q^2*(2*√3*N t))) :
    3*(∫ t, S t) ≤ scale*(q₁*((2*cₐ.c₁)*(∫ t, P t) + (2*cₐ.c₂)*(∫ t, X t)) +
      lineRate q₀*(cₐ.c₃*(∫ t, M t) + cₐ.c₄*(805/1000)*((∫ t, N t)/constant)) -
      (q₁-q₀)*((2*cₐ.c₁)*(∫ t in I, P t)) -
      (lineRate q₀-lineRate q₁)*
        (cₐ.c₃*(∫ t in Iᶜ, M t) + cₐ.c₄*(805/1000)*((∫ t in Iᶜ, N t)/constant))) := by
  have h₁ := hp.const_mul ((2*cₐ.c₁))
  have h₂ := hx.const_mul ((2*cₐ.c₂))
  have h₃ := hm.const_mul (cₐ.c₃)
  have h₄ := (hn.div_const constant).const_mul (cₐ.c₄*(805/1000))
  have h₅ := ((h₁.add h₂).const_mul q₁).add ((h₃.add h₄).const_mul (lineRate q₀))
  have h₆ := (h₁.indicator hI).const_mul (q₁-q₀)
  have h₇ := ((h₃.add h₄).indicator hI.compl).const_mul (lineRate q₀-lineRate q₁)
  have hu := integral_mono_ae (hs.const_mul 3) (((h₅.sub h₆).sub h₇).const_mul scale) (by
    filter_upwards [he] with t ht
    obtain ⟨a,b,c,d,e⟩ := ht
    simp only [Pi.sub_apply,Pi.add_apply,Set.indicator,Set.mem_compl_iff]
    exact arc_coeff_point cₐ hcₐ hq₀ hq a b c d e (t ∈ I))
  rw [integral_const_mul, integral_const_mul, integral_sub' (h₅.sub h₆) h₇,integral_sub' h₅ h₆,
    integral_add' ((h₁.add h₂).const_mul q₁) ((h₃.add h₄).const_mul (lineRate q₀)),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add' h₁ h₂,integral_add' h₃ h₄,integral_indicator hI,integral_indicator hI.compl,
    integral_add' h₃.integrableOn h₄.integrableOn] at hu
  simpa only [integral_const_mul,integral_div] using hu

end Center
end Strichartz.Free
