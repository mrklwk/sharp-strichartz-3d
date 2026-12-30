module

public import Strichartz.SharpExtractCases
import all Strichartz.SharpExtractCases

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The scalar and integration steps in (23)–(27) of the planar deficit argument.
The hypotheses separate the estimates for projections onto collision invariants
from the identities for the continuous Gaussian frame. -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Stability

/-- Four compression bounds (24), with the proposed spectral constants. -/
structure Compression (D : ℝ) (C : ℕ → ℝ) : Prop where
  one : C 1 = 1
  two : C 2 = 1 - D
  step : ∀ k : ℕ, 2 ≤ k → k ≤ 5 →
    C k ^ 2 ≤ C (k - 1) * (C (k+1) + ((2*(k:ℝ)+1)/(k:ℝ)^3) * (C k - C (k+1)))

private theorem ratio {b c d D r s u : ℝ} (hb : 0 < b) (hc : 0 < c) (hu : u < 1)
    (hs : r = (1-u)*s) (hr : b*(1-r*D) ≤ c)
    (h : c^2 ≤ b * (d + u*(c-d))) : c*(1-s*D) ≤ d := by
  apply le_of_mul_le_mul_left _ (mul_pos hb (sub_pos.mpr hu))
  rw [hs] at hr
  linarith only [h,mul_le_mul_of_nonneg_right hr hc.le]

theorem Compression.lower {C : ℕ → ℝ} {D : ℝ} (hc : Compression D C)
    (hd : D < 29/200) : 0 < C 5 ∧ C 5*(1-960/209*D) ≤ C 6 := by
  have h1 : 0 < C 1 := by rw [hc.one]; norm_num
  have h2 : 0 < C 2 := by rw [hc.two]; linarith
  have r2 : C 1*(1-1*D) ≤ C 2 := by rw [hc.one,hc.two]; simp
  have r3 : C 2*(1-8/3*D) ≤ C 3 :=
    ratio h1 h2 (by norm_num) (by norm_num) r2 (hc.step 2 le_rfl (by decide))
  have h3 : 0 < C 3 := lt_of_lt_of_le (mul_pos h2 (by linarith only [hd])) r3
  have r4 : C 3*(1-18/5*D) ≤ C 4 :=
    ratio h2 h3 (by norm_num) (by norm_num) r3 (hc.step 3 (by decide) (by decide))
  have h4 : 0 < C 4 := lt_of_lt_of_le (mul_pos h3 (by linarith only [hd])) r4
  have r5 : C 4*(1-1152/275*D) ≤ C 5 :=
    ratio h3 h4 (by norm_num) (by norm_num) r4 (hc.step 4 (by decide) (by decide))
  have h5 : 0 < C 5 := lt_of_lt_of_le (mul_pos h4 (by linarith only [hd])) r5
  exact ⟨h5,ratio h4 h5 (by norm_num) (by norm_num) r5 (hc.step 5 (by decide) le_rfl)⟩

/-- Exactly the three integrals used from (26), and the tangent estimate. -/
structure Frame {α : Type} [MeasurableSpace α] (ν : Measure α) (U B : α → ℝ)
    (C : ℕ → ℝ) (m : ℝ) : Prop where
  pos : ∀ᵐ x ∂ν, 0 ≤ U x
  tangent : ∀ᵐ x ∂ν, B x ≤ 4*(m - U x)
  i5 : Integrable (fun x => U x ^ 5) ν
  i6 : Integrable (fun x => U x ^ 6) ν
  ib : Integrable (fun x => U x ^ 5 * B x) ν
  e5 : (∫ x, U x ^ 5 ∂ν) = C 5/75
  e6 : (∫ x, U x ^ 6 ∂ν) = C 6/144
  eb : 6*(∫ x, U x ^ 5 * B x ∂ν) = 3*(∫ x, U x ^ 6 ∂ν)

theorem Frame.upper {α : Type} [MeasurableSpace α] {ν : Measure α} {U B : α → ℝ}
    {C : ℕ → ℝ} {m : ℝ} (hf : Frame ν U B C m) :
    9/8*(C 6/144) ≤ m*(C 5/75) := by
  have h := integral_mono_ae hf.ib (((hf.i5.const_mul m).sub hf.i6).const_mul 4)
    (by
      filter_upwards [hf.pos,hf.tangent] with x hp hb
      dsimp
      linarith only [mul_le_mul_of_nonneg_left hb (pow_nonneg hp 5)])
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul, integral_sub (hf.i5.const_mul m) hf.i6,integral_const_mul] at h
  rw [← hf.e6,← hf.e5]
  linarith only [h,hf.eb]

/-- Sharp intermediate lower bound for the maximal squared Gaussian overlap. -/
theorem overlap_bound {C : ℕ → ℝ} {D m : ℝ} (hc : Compression D C)
    (hd : D < 29/200) (hf : 9/8*(C 6/144) ≤ m*(C 5/75)) :
    5235/26752 < m := by
  obtain ⟨h5,h6⟩ := hc.lower hd
  apply lt_of_mul_lt_mul_left _ h5.le
  linarith only [h6,hf,mul_lt_mul_of_pos_left hd h5]

end Strichartz.Free.Stability
