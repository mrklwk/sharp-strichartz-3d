module

public import Strichartz.SeedLow
import all Strichartz.SeedLow
public import Strichartz.SeedHigh
import all Strichartz.SeedHigh
public import Strichartz.SeedLower
import all Strichartz.SeedLower
public import Strichartz.SeedSupport
import all Strichartz.SeedSupport

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exclusion of small leading line overlap at a late regularized maximum.
This bypasses the auxiliary frame argument on real spheres. -/
noncomputable section
namespace Strichartz.Free.Decomposition
open Gauss Schmidt.Joint
variable {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι) {n : ℕ}

theorem joint_ceiling (h : LateMaximum n F) (hm : d.MixedLimit)
    (hl : 59/200 ≤ d.t) (hd : 29/66*(1-639/1000*(1+d.t^2)) ≤ 1-d.headPlane) :
    d.gap₁₀ + (32/25)*d.gap₆ < 2228/10000 := by
  by_contra! hbad
  have hu := (d.leader h).2.le
  rcases le_total d.t (360/1000) with h₀|h₀
  · obtain ⟨hc,hr⟩ := seed0 (by linarith only [hl]) h₀
    exact hc.exclude_rate seed_support (by norm_num) (by norm_num) (by norm_num)
      d h rfl hm hd hr hbad
  rcases le_total d.t (420/1000) with h₁|h₁
  · obtain ⟨hc,hr⟩ := seed1 h₀ h₁
    exact hc.exclude_rate seed_support (by norm_num) (by norm_num) (by norm_num)
      d h rfl hm hd hr hbad
  rcases le_total d.t (489/1000) with h₂|h₂
  · obtain ⟨hc,hr⟩ := seed2 h₁ h₂
    exact hc.exclude_rate seed_support (by norm_num) (by norm_num) (by norm_num)
      d h rfl hm hd hr hbad
  obtain ⟨hc,hr⟩ := seed3 h₂ (by linarith only [hu])
  exact hc.exclude_rate seed_support (by norm_num) (by norm_num) (by norm_num)
    d h rfl hm hd hr hbad

theorem line_at_maximum (h : LateMaximum n F) (hm : d.MixedLimit)
    (hr : d.Refined) (hb : ¬PlaneLarge F) (ht : ¬Stability.Exception)
    {a : ℂ} {p : LineH} (hp : d.BestLine a p) :
    2/5 < 1-d.miss p ∧ d.miss p < 39/250 ∧ 2*d.miss p/3 ≤ d.gap₆ := by
  have hs := fun hd => (Stability.head_or_exception d hd).resolve_right ht
  have hg := (d.gap_of_stable h hm hr hb hs).1
  have hx : d.gap₁₀ + (32/25)*d.gap₆ < 2228/10000 := by
    rcases hr.2.2.2 with ⟨hd,hl,_⟩|⟨hd,hl,_⟩
    · apply d.joint_ceiling h hm (by linarith only [hl])
      nlinarith only [hd,hl]
    obtain ⟨a',p',hw,hd'⟩ := hs hd
    exact d.joint_ceiling h hm hl.le (by linarith only [hd',d.plane_constraint hb hw])
  have ho : 2/5 < 1-d.miss p := lt_of_not_ge fun hn => hx.not_ge (d.seed_lower hp hn)
  exact ⟨ho,d.sixth_of_overlap hp hg ho.le⟩

end Strichartz.Free.Decomposition
