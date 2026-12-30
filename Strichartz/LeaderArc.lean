module

public import Strichartz.LeaderArcSlice
import all Strichartz.LeaderArcSlice

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Time-dependent weights for the centered estimate

The set I can be any measurable subset of free time. The two subtracted
terms keep the planar mass on I and both line masses on its complement.
All masses here use free coordinates and the cube uses the true supremum.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate Classical
namespace Strichartz.Free
open Lens Variational SmoothMax Extract
namespace Center

def scale := 112867/100000 * value J
def lineRate (q : ℝ) := q⁻¹^2

theorem arc_point {q₀ q₁ p x M N S : ℝ} (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (h : ∀ q : ℝ, 0 < q → 3*S ≤ C*(3397/1000*q*p + 516/10000*q*x +
      7047/10000/q^2*M + 9987/10000/q^2*(2*√3*N))) (i : Prop) :
    3*S ≤ scale*(q₁*(3397/1000*p + 516/10000*x) +
      lineRate q₀*(7047/10000*M + 9987/10000*(805/1000)*(N/value J)) -
      (q₁-q₀)*(if i then 3397/1000*p else 0) -
      (lineRate q₀-lineRate q₁)*
        (if ¬ i then 7047/10000*M + 9987/10000*(805/1000)*(N/value J) else 0)) := by
  have hk := law.value_pos
  have hs : 0 < scale := by unfold scale; positivity
  have hq₁ := hq₀.trans_le hq
  have he (q : ℝ) (hw : 0 < q) : 3*S ≤ scale*(q*(3397/1000*p + 516/10000*x) +
      lineRate q*(7047/10000*M + 9987/10000*(805/1000)*(N/value J))) := by
    have h₁ : C*(2*√3)*N ≤ scale*(805/1000)*(N/value J) := by
      refine (mul_le_mul_of_nonneg_right C_line_le hn).trans_eq ?_
      unfold scale
      field_simp
    have h₂ : C ≤ scale := C_le
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 3397/1000*q*p + 516/10000*q*x +
      7047/10000/q^2*M by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 9987/10000/q^2 by positivity)
    have h₅ := h q hw
    unfold lineRate
    simp only [div_eq_mul_inv,inv_pow] at h₃ h₄ h₅ ⊢
    linarith only [h₃,h₄,h₅]
  by_cases hi : i
  · simp only [hi,↓reduceIte,not_true_eq_false]
    linarith only [he q₀ hq₀,mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hq)) hx]
  · simp only [hi,↓reduceIte,not_false_eq_true]
    linarith only [he q₁ hq₁]

theorem arc_integral {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    {P X M N S : ℝ → ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    (hp : Integrable P) (hx : Integrable X) (hm : Integrable M) (hn : Integrable N)
    (hs : Integrable S)
    (he : ∀ᵐ t ∂volume, 0 ≤ P t ∧ 0 ≤ X t ∧ 0 ≤ M t ∧ 0 ≤ N t ∧
        ∀ q : ℝ, 0 < q → 3*S t ≤ C*(3397/1000*q*P t + 516/10000*q*X t +
          7047/10000/q^2*M t + 9987/10000/q^2*(2*√3*N t))) :
    3*(∫ t, S t) ≤ scale*(q₁*(3397/1000*(∫ t, P t) + 516/10000*(∫ t, X t)) +
      lineRate q₀*(7047/10000*(∫ t, M t) + 9987/10000*(805/1000)*((∫ t, N t)/value J)) -
      (q₁-q₀)*(3397/1000*(∫ t in I, P t)) -
      (lineRate q₀-lineRate q₁)*
        (7047/10000*(∫ t in Iᶜ, M t) + 9987/10000*(805/1000)*((∫ t in Iᶜ, N t)/value J))) := by
  have h₁ := hp.const_mul (3397/1000)
  have h₂ := hx.const_mul (516/10000)
  have h₃ := hm.const_mul (7047/10000)
  have h₄ := (hn.div_const (value J)).const_mul (9987/10000*(805/1000))
  have h₅ := ((h₁.add h₂).const_mul q₁).add ((h₃.add h₄).const_mul (lineRate q₀))
  have h₆ := (h₁.indicator hI).const_mul (q₁-q₀)
  have h₇ := ((h₃.add h₄).indicator hI.compl).const_mul (lineRate q₀-lineRate q₁)
  have hu := integral_mono_ae (hs.const_mul 3) (((h₅.sub h₆).sub h₇).const_mul scale) (by
    filter_upwards [he] with t ht
    obtain ⟨a,b,c,d,e⟩ := ht
    simp only [Pi.sub_apply,Pi.add_apply,Set.indicator,Set.mem_compl_iff]
    exact arc_point hq₀ hq a b c d e (t ∈ I))
  rw [integral_const_mul, integral_const_mul, integral_sub' (h₅.sub h₆) h₇,integral_sub' h₅ h₆,
    integral_add' ((h₁.add h₂).const_mul q₁) ((h₃.add h₄).const_mul (lineRate q₀)),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add' h₁ h₂,integral_add' h₃ h₄,integral_indicator hI,integral_indicator hI.compl,
    integral_add' h₃.integrableOn h₄.integrableOn] at hu
  simpa only [integral_const_mul,integral_div] using hu

end Center
end Strichartz.Free
