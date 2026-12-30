module

public import Strichartz.StabilityRadial
import all Strichartz.StabilityRadial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Uniform upper bound for every nonconstant entry of (24), for k=2,3,4,5.
The tail in k=3 uses x^(7/2) ≤ x³(1+x)/2 and hence only polynomial
integration, with no fractional powers at a boundary. -/
noncomputable section
open Real MeasureTheory
namespace Strichartz.Free.Stability

private theorem int_poly (a b c d e f : ℝ) :
    (∫ t in (0:ℝ)..1, a*t^0+b*t^1+c*t^2+d*t^3+e*t^4+f*t^5) =
      a+b/2+c/3+d/4+e/5+f/6 := by
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

def major (k : ℕ) (t : ℝ) :=
  if k = 3 then (M k t)^3*(1+M k t)/2 else (M k t)^3

private theorem radial_limit {k : ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ 5) :
    (∫ t in (0:ℝ)..1, density k t * major k t) ≤ (slotLimit k:ℝ) := by
  interval_cases k
  · have he (t : ℝ) : density 3 t * major 3 t =
        5/6561*t^0+124/6561*t^1+352/2187*t^2+3328/6561*t^3+2048/6561*t^4+0*t^5 := by
      norm_num [density,major,M]
      ring
    simp_rw [he]
    rw [int_poly]
    norm_num [slotLimit]
  · have he (t : ℝ) : density 4 t * major 4 t =
        1/2048*t^0+11/512*t^1+315/1024*t^2+675/512*t^3+(-3375/2048)*t^4+0*t^5 := by
      norm_num [density,major,M]
      ring
    simp_rw [he]
    rw [int_poly]
    norm_num [slotLimit]
  · have he (t : ℝ) : density 5 t * major 5 t =
        3/15625*t^0+42/3125*t^1+951/3125*t^2+6264/3125*t^3+
          (-15552/3125)*t^4+41472/15625*t^5 := by
      norm_num [density,major,M]
      ring
    simp_rw [he]
    rw [int_poly]
    norm_num [slotLimit]

private theorem slot_high {a b k : ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ 5)
    (hab : b ≤ a) (hb : 0 < b) (hn : 6 ≤ a+b) (hn' : k = 3 → 7 ≤ a+b) :
    slotEntry k (a+b) b ≤ slotLimit k := by
  suffices (slotEntry k (a+b) b:ℝ) ≤ (slotLimit k:ℝ) by exact_mod_cast this
  rw [← radial_identity h₁ h₂]
  refine le_trans ?_ (radial_limit h₁ h₂)
  have hk : 3 ≤ (k:ℝ) := by exact_mod_cast h₁
  have hm : Continuous (major k) := by unfold major M; split <;> fun_prop
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by unfold density angular; fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold density; fun_prop) _ _)
  intro t ht
  have hk' : 0 ≤ (k:ℝ)^2 - 1 := by nlinarith
  have ht' := sub_nonneg.mpr ht.2
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ density k t from
    mul_nonneg (by linarith) (pow_nonneg ht' _))
  apply angle_high hab hb (by linarith) ht
  intro z hz
  have h0 : 0 ≤ M k t := div_nonneg (add_nonneg zero_le_one
    (mul_nonneg hk' ht.1)) (sq_nonneg _)
  have hM : M k t ≤ 1 := by
    unfold M
    apply (div_le_one (by nlinarith)).mpr
    linarith only [mul_nonneg hk' ht']
  rw [major]
  split
  · exact seventh_bound h0 hM (hn' ‹k = 3›) hz
  · exact high_bound h0 hM hn hz

private theorem slot_two {a b : ℕ} (hab : b ≤ a) (hb : 0 < b) (hn : 10 ≤ a+b) :
    slotEntry 2 (a+b) b ≤ slotLimit 2 := by
  have he : (slotEntry 2 (a+b) b:ℝ) = angular a b (-1/2) 3 := by
    rw [slotEntry,Nat.add_sub_cancel,angular]
    push_cast
    norm_num
  suffices (slotEntry 2 (a+b) b:ℝ) ≤ (slotLimit 2:ℝ) by exact_mod_cast this
  rw [he]
  exact (angle_two hab hb hn).trans (by norm_num [slotLimit])

private theorem slot_axis {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) :
    slotEntry k n 0 ≤ slotLimit k := by
  have he : slotEntry k n 0 = (-1/(k:ℚ))^n := by simp [slotEntry]
  rw [he,slotLimit]
  have hk' : 2 ≤ (k:ℚ) := by exact_mod_cast hk
  have hp : 0 < (k:ℚ) := by linarith
  by_cases h : n = 1
  · rw [h,pow_one]
    exact le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le) (by positivity)
  refine (le_abs_self _).trans ?_
  rw [abs_pow,abs_div,abs_neg,abs_one,abs_of_pos hp]
  have hu : 1/(k:ℚ) ≤ 1 := by rw [div_le_one hp]; linarith
  refine (pow_le_pow_of_le_one (by positivity) hu (show 2 ≤ n by omega)).trans ?_
  field_simp
  linarith

theorem slot_spectrum {k n b : ℕ} (h₁ : 2 ≤ k) (h₂ : k ≤ 5)
    (hn : 0 < n) (hb : 2*b ≤ n) : slotEntry k n b ≤ slotLimit k := by
  by_cases h : b = 0
  · exact h ▸ slot_axis h₁ hn
  have hp : 0 < b := by omega
  have hl : b ≤ n-b := by omega
  have he : n-b+b = n := by omega
  by_cases ht : k = 2
  · subst k
    by_cases h : n < 10
    · exact slot_small_two ⟨n,h⟩ ⟨b,by omega⟩ hp hb
    simpa only [he] using slot_two hl hp (by omega)
  by_cases hs : k = 3
  · subst k
    by_cases h : n < 7
    · exact slot_small_three ⟨n,h⟩ ⟨b,by omega⟩ hp hb
    simpa only [he] using slot_high (k := 3) le_rfl (by decide) hl hp (by omega) (by omega)
  by_cases h : n < 6
  · rcases show k = 4 ∨ k = 5 by omega with rfl|rfl
    · exact slot_small_four ⟨n,h⟩ ⟨b,by omega⟩ hp hb
    · exact slot_small_five ⟨n,h⟩ ⟨b,by omega⟩ hp hb
  simpa only [he] using slot_high (k := k) (by omega) h₂ hl hp (by omega) (by omega)

end Strichartz.Free.Stability
