module

public import Strichartz.LeaderEndpoints
import all Strichartz.LeaderEndpoints

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Signed comparison for the two-arc test with the first row of Lemma 5 -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens Variational SmoothMax Extract Affine
namespace ArcTest
open Schmidt

def B (t q : ℝ) := Center.scale * (A t * q * (3397/1000) + 2*Schmidt.U t)
def X (t q : ℝ) := Center.scale * (A t * q * (516/10000) + 2*t^2)
def M (t q : ℝ) := Center.scale * A t * Center.lineRate q * (7047/10000)
def N (t q : ℝ) := Center.scale * A t * Center.lineRate q * (9987/10000)*(805/1000)
def coeff (t : ℝ) := Center.scale * A t
def intercept (t y q₀ q₁ : ℝ) :=
  3*value J*(Q t - (999999/1000000)*y*T 1) + B t q₁ + M t q₀ + N t q₀ +
    Center.scale * (Schmidt.U t + t^2/3)

theorem signs {t : ℝ} (hl : 0 ≤ t) (hu : t < 281/500) :
    0 ≤ A t ∧ 0 ≤ Q t := by
  have h₁ : 0 ≤ 1-j t := by unfold j; linarith only [hu]
  have h₂ : 0 ≤ R t := by
    unfold R w
    linarith only [pow_le_pow_left₀ hl hu.le 2]
  refine ⟨by unfold Schmidt.A; positivity,?_⟩
  let z := 281/500 - t
  have hz : 0 ≤ z := sub_nonneg.mpr hu.le
  have hs : z ≤ 1 := by unfold z; linarith only [hl]
  have hm (i : ℕ) : z^(i+1) ≤ z^i := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hz _) hs
  unfold Q j R Schmidt.A
  unfold j R w
  rw [show t = 281/500-z by unfold z; ring]
  have h₃ : z^3 ≤ z^2 := hm 2
  have h₄ : z^4 ≤ z^3 := hm 3
  have h₆ : z^6 ≤ z^5 := hm 5
  linarith only [h₃,h₄,h₆,pow_nonneg hz 5,pow_nonneg hz 2,hz]

end ArcTest

namespace Decomposition
open ArcTest
variable {F : H} {ι : Type} (d : Decomposition F ι) [Countable ι] [Nonempty ι] {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem arc_comparison (h : LateMaximum n F) {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    {I : Set ℝ} (hI : MeasurableSet I) {y : ℝ} (hy : 0 < y) (he : y^3 = Schmidt.w d.t) :
    M d.t q₀*d.gap₆ + N d.t q₀*d.gap₁₀ +
      coeff d.t * (d.lineSaving I q₀ q₁ + d.planeSaving I q₀ q₁) <
      obj (intercept d.t y q₀ q₁) (B d.t q₁) (ArcTest.X d.t q₁) (1-d.headPlane) d.mixedPlane := by
  obtain ⟨ha,hb⟩ := signs (t:=d.t) (div_nonneg (sqrt_nonneg _) d.first_pos.le) (d.leader h).2
  have h₁ := d.late_signed h hy he
  rw [d.free_split] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (d.arc_center hq₀ hq hI) ha
  have h₃ := mul_le_mul_of_nonneg_left (law.le_value d.G_unit) hb
  have h₄ := d.quadratic_bound
  unfold quadraticEstimate Schmidt.last at h₄
  unfold obj intercept B ArcTest.X M N coeff Center.scale
  unfold Center.scale at h₂
  linarith only [h₁,h₂,h₃,h₄]

end Decomposition
end Strichartz.Free
