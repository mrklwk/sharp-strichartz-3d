module

public import Strichartz.ReplaceApply
import all Strichartz.ReplaceApply

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! All four large-deficit intervals, with exact rational thresholds. -/
noncomputable section
namespace Strichartz.Free.Decomposition
open Schmidt.Joint Schmidt.Replace Gauss
variable {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι)
  {n : ℕ} {a : ℂ} {p : LineH}

theorem large_dichotomy (h : LateMaximum n F) (hm : d.MixedLimit)
    (hd : 29/200 ≤ 1-d.headPlane) (hl : 17/50 ≤ d.t)
    (hp : d.BestLine a p) (hv : 2*d.miss p/3 ≤ d.gap₆) (hb : d.LineLevels p) :
    d.miss p < 41/1000 ∧ ¬d.Multiplier p := by
  have ht := (d.leader h).2.le
  have hs := Schmidt.support
  rw [Schmidt.constants.1,Schmidt.constants.2.1] at hs
  rcases le_total d.t (159/400) with h₁|h₁
  · have hh : d.miss p < 41/1000 := by
      by_contra! hu
      exact (strong0 hl h₁).exclude low_support (by norm_num) (by norm_num)
        zero_lt_one d h rfl hm hd (by linarith only [hv,hu]) (hb.1 hu)
    have hu : d.miss p < 41/1000 := by linarith only [hh]
    refine ⟨hu,d.replace_excludes (S:=41/959) (e:=1) h hm hp hd hu.le (by norm_num) (by norm_num)
      (by norm_num) ?_ (test00 hl h₁) (test01 hl h₁)⟩
    exact (d.ratio_le hh.le (by norm_num)).trans (by norm_num)
  rcases le_total d.t (9/20) with h₂|h₂
  · have hh : d.miss p < 41/1000 := by
      by_contra! hu
      exact (strong1 h₁ h₂).exclude low_support (by norm_num) (by norm_num)
        zero_lt_one d h rfl hm hd (by linarith only [hv,hu]) (hb.1 hu)
    have hu : d.miss p < 41/1000 := by linarith only [hh]
    refine ⟨hu,d.replace_excludes (S:=41/959) (e:=0) h hm hp hd hu.le (by norm_num) (by norm_num)
      (by norm_num) ?_ (test10 h₁ h₂) (test11 h₁ h₂)⟩
    exact (d.ratio_le hh.le (by norm_num)).trans (by norm_num)
  rcases le_total d.t (51/100) with h₃|h₃
  · have hh : d.miss p < 34/1000 := by
      by_contra! hu
      exact (strong2 h₂ h₃).exclude hs (by norm_num) (by norm_num)
        zero_lt_one d h rfl hm hd (by linarith only [hv,hu]) (hb.2.1 hu)
    have hu : d.miss p < 41/1000 := by linarith only [hh]
    refine ⟨hu,d.replace_excludes (S:=17/483) (e:=0) h hm hp hd hu.le (by norm_num) (by norm_num)
      (by norm_num) ?_ (test20 h₂ h₃) (test21 h₂ h₃)⟩
    exact (d.ratio_le hh.le (by norm_num)).trans (by norm_num)
  have hh : d.miss p < 28/1000 := by
    by_contra! hu
    exact (strong3 h₃ ht).exclude hs (by norm_num) (by norm_num)
      zero_lt_one d h rfl hm hd (by linarith only [hv,hu]) (hb.2.2 hu)
  have hu : d.miss p < 41/1000 := by linarith only [hh]
  refine ⟨hu,d.replace_excludes (S:=7/243) (e:=0) h hm hp hd hu.le (by norm_num) (by norm_num)
    (by norm_num) ?_ (test30 h₃ ht) (test31 h₃ ht)⟩
  exact (d.ratio_le hh.le (by norm_num)).trans (by norm_num)

end Strichartz.Free.Decomposition
