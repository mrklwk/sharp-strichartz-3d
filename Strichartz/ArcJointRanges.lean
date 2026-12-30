module

public import Strichartz.ArcJointNear
import all Strichartz.ArcJointNear
public import Strichartz.ArcJointFar
import all Strichartz.ArcJointFar
public import Strichartz.ArcJointBoth
import all Strichartz.ArcJointBoth

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Equal weights for the entire remaining range. The estimates concern the
original line vector. They do not assume the one-dimensional stability theorem. -/
noncomputable section
namespace Strichartz.Free.Decomposition
open Gauss Schmidt.Joint
variable {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι) {n : ℕ}

theorem gap_small (h : LateMaximum n F) (hm : d.MixedLimit)
    (hl : 59/200 ≤ d.t) (hd : 29/66*(1-639/1000*(1+d.t^2)) ≤ 1-d.headPlane) :
    d.gap₆ < 13/125 := by
  by_contra! hv
  have hu := (d.leader h).2.le
  rcases le_total d.t (72249/200000) with h₁|h₁
  · exact (near0 hl h₁).exclude low_support (by norm_num) (by norm_num)
      (by norm_num) d h rfl hm hd hv d.gap₁₀_nonneg
  rcases le_total d.t (19/50) with h₂|h₂
  · exact (near1 h₁ h₂).exclude low_support (by norm_num) (by norm_num)
      (by norm_num) d h rfl hm hd hv d.gap₁₀_nonneg
  rcases le_total d.t (417/1000) with h₃|h₃
  · exact (near2 h₂ h₃).exclude low_support (by norm_num) (by norm_num)
      (by norm_num) d h rfl hm hd hv d.gap₁₀_nonneg
  have hs := Schmidt.support
  rw [Schmidt.constants.1,Schmidt.constants.2.1] at hs
  rcases le_total d.t (49/100) with h₄|h₄
  · exact (near3 h₃ h₄).exclude hs (by norm_num) (by norm_num)
      (by norm_num) d h rfl hm hd hv d.gap₁₀_nonneg
  exact (near4 h₄ hu).exclude hs (by norm_num) (by norm_num)
    (by norm_num) d h rfl hm hd hv d.gap₁₀_nonneg

theorem gap_large (h : LateMaximum n F) (hm : d.MixedLimit)
    (hl : 17/50 ≤ d.t) (hd : 29/200 ≤ 1-d.headPlane) :
    d.gap₆ < 1/20 ∧ (d.gap₆ < 143/5000 ∨ d.gap₁₀ < 69/2000) := by
  have hu := (d.leader h).2.le
  have hs := Schmidt.support
  rw [Schmidt.constants.1,Schmidt.constants.2.1] at hs
  constructor
  · by_contra! hv
    rcases le_total d.t (159/400) with h₁|h₁
    · exact (far0 hl h₁).exclude low_support (by norm_num) (by norm_num)
        zero_lt_one d h rfl hm hd hv d.gap₁₀_nonneg
    rcases le_total d.t (11/25) with h₂|h₂
    · exact (far1 h₁ h₂).exclude low_support (by norm_num) (by norm_num)
        zero_lt_one d h rfl hm hd hv d.gap₁₀_nonneg
    exact (far2 h₂ hu).exclude hs (by norm_num) (by norm_num)
      zero_lt_one d h rfl hm hd hv d.gap₁₀_nonneg
  · by_contra! hv
    rcases le_total d.t (159/400) with h₁|h₁
    · exact (both0 hl h₁).exclude low_support (by norm_num) (by norm_num)
        zero_lt_one d h rfl hm hd hv.1 hv.2
    rcases le_total d.t (11/25) with h₂|h₂
    · exact (both1 h₁ h₂).exclude low_support (by norm_num) (by norm_num)
        zero_lt_one d h rfl hm hd hv.1 hv.2
    exact (both2 h₂ hu).exclude hs (by norm_num) (by norm_num)
      zero_lt_one d h rfl hm hd hv.1 hv.2

theorem gap_of_stable (h : LateMaximum n F) (hm : d.MixedLimit)
    (hr : d.Refined) (hp : ¬PlaneLarge F)
    (hs : 1-d.headPlane < 29/200 → d.StablePlane) :
    d.gap₆ < 13/125 ∧ (29/200 ≤ 1-d.headPlane →
      d.gap₆ < 1/20 ∧ (d.gap₆ < 143/5000 ∨ d.gap₁₀ < 69/2000)) := by
  rcases hr.2.2.2 with ⟨hd,ht,_⟩|⟨hd,ht,_⟩
  · have hg := d.gap_large h hm ht.le hd
    exact ⟨by linarith only [hg.1],fun _ => hg⟩
  obtain ⟨a,p,hw,hd'⟩ := hs hd
  exact ⟨d.gap_small h hm ht.le (by linarith only [hd',d.plane_constraint hp hw]),
    fun he => (hd.not_ge he).elim⟩

end Strichartz.Free.Decomposition
