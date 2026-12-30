module

public import Strichartz.SphFinish
import all Strichartz.SphFinish
public import Strichartz.SphAllMass
import all Strichartz.SphAllMass
public import Strichartz.SharpXVI
import all Strichartz.SharpXVI

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Sharpness at the closed Gaussian threshold and the planar threshold -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

theorem polynomial_tests : PolynomialTest.Tests :=
  PolynomialTest.tests_of_finite PolynomialTest.finite_test

theorem joint_test : JointTests := polynomial_tests.joint

def GaussianLevel (f : H) := ∃ g : H, Gaussian g ∧ 191/1000 ≤ ‖⟪f,g⟫_ℂ‖^2

variable {f : H}

theorem closest_closed (hf : ‖f‖ = 1) (hl : GaussianLevel f) :
    ∃ (g : H) (c s : ℝ), Closest f g c s ∧ s ≤ 809/191 := by
  obtain ⟨g₀,hg₀,hh⟩ := hl
  have hp : 0 < ‖⟪f,g₀⟫_ℂ‖ := by nlinarith [norm_nonneg ⟪f,g₀⟫_ℂ]
  obtain ⟨v,hv,hm⟩ := nearest hg₀ hp
  let r := ‖⟪f,v⟫_ℂ‖
  have hr : 0 < r := hp.trans_le (hm _ hg₀)
  obtain ⟨g,hg,he⟩ := align hv hr
  refine ⟨g,r⁻¹,(r⁻¹)^2-1,⟨hf,hg,by positivity,?_,by ring,?_⟩,?_⟩
  · rw [he,← Complex.ofReal_mul,inv_mul_cancel₀ hr.ne',Complex.ofReal_one]
  · intro h hv'
    rw [inv_mul_le_iff₀ hr,mul_one]
    exact hm h hv'
  · have hs : 191/1000 ≤ r^2 := hh.trans (pow_le_pow_left₀ hp.le (hm _ hg₀) 2)
    have hc : (r⁻¹)^2 ≤ 1000/191 := by
      rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
      linarith only [hs]
    linarith only [hc]

theorem level_concentration (hf : ‖f‖ = 1) (ho : GaussianLevel f ∨ PlaneLarge f)
    (hd : value J-J f ≤ value J/10^14) :
    ∃ g : H, Gaussian g ∧ value J*(1-‖⟪f,g⟫_ℂ‖) ≤ 676*(value J-J f) := by
  have hl : GaussianLevel f := by
    rcases ho with h | h
    · exact h
    · obtain ⟨g,hg,hs⟩ := h.large hf hd
      exact ⟨g,hg,hs.le⟩
  obtain ⟨g,c,s,a,hu⟩ := closest_closed hf hl
  have hb := a.mixed (all_mass_of_low PolynomialTest.low_tests a.gauss a.orthogonal a.curvature)
  exact ⟨g,a.gauss,(a.estimate hu hd (fun _ => hb)).2⟩

theorem level_sharp (hf : ‖f‖ = 1) (ho : GaussianLevel f ∨ PlaneLarge f)
    (hd : value J-J f ≤ value J/10^14) :
    J f ≤ constant ∧ (J f = constant ↔ Gaussian f) := by
  obtain ⟨_,hg,he⟩ := level_concentration hf ho hd
  obtain ⟨h,hr⟩ := sharp_of_concentration hf hg hd he
  exact ⟨h,hr,fun hg => hg.value_eq⟩

theorem level_optimizer (hf : ‖f‖ = 1) (he : J f = value J)
    (ho : GaussianLevel f ∨ PlaneLarge f) :
    Gaussian f ∧ best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) := by
  have hp := law.value_pos
  have hd : value J - J f ≤ value J/10^14 := by rw [he,sub_self]; positivity
  obtain ⟨hb,hr⟩ := level_sharp hf ho hd
  have ht := le_antisymm (he.symm.trans_le hb) gaussian_le_value
  exact ⟨hr.mp (he.trans ht),best_of_exact ht⟩

theorem level_sequence {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1)
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J)))
    (ho : ∃ᶠ n in atTop, GaussianLevel (u n) ∨ PlaneLarge (u n)) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) := by
  apply best_of_exact
  apply value_of_frequent ht
  intro h
  apply ho
  filter_upwards [h,near_eventually ht] with n hn hd hl
  exact hn (level_sharp (hu n) hl hd).1

end Strichartz.Free.Gauss
