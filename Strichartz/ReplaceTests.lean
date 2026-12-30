module

public import Strichartz.ReplaceBound
import all Strichartz.ReplaceBound

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The two ends of the interval in s suffice by the chord argument. -/
noncomputable section
namespace Strichartz.Schmidt.Replace
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem test00 {t : ℝ} (hl : 17/50 ≤ t) (hu : t ≤ 159/400) :
    At t (0) 1 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have hf : factor 1 = 70459/100000 := by norm_num [factor,E]
  apply Joint.half
  · simp only [charge,bound,slope,cost,hf,A,E,a,w]
    linarith only [h 0 4,h 1 3,h 2 2,h 3 1,h 4 0]
  · simp [mixed]
  · simp only [charge,base,line,bound,slope,cost,hf,mixed,root,A,B,E,F,H,a,β,C,w]
    linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem test01 {t : ℝ} (hl : 17/50 ≤ t) (hu : t ≤ 159/400) :
    At t (41/959) 1 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have hf : factor 1 = 70459/100000 := by norm_num [factor,E]
  apply Joint.half
  · simp only [charge,bound,slope,cost,hf,A,E,a,w]
    linarith only [h 0 4,h 1 3,h 2 2,h 3 1,h 4 0]
  · simp [mixed]
  · simp only [charge,base,line,bound,slope,cost,hf,mixed,root,A,B,E,F,H,a,β,C,w]
    linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem test10 {t : ℝ} (hl : 159/400 ≤ t) (hu : t ≤ 9/20) :
    At t (0) 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have hf : factor 0 = 128/1000 := by norm_num [factor,E]
  apply Joint.planar ht
  · unfold mixed E; norm_num; positivity
  · simp only [charge,bound,slope,cost,hf,A,E,a,w,mixed]
    linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
  · simp only [charge,base,line,bound,slope,cost,hf,mixed,root,A,B,E,F,H,a,β,C,w]
    linarith only [h 0 10,h 1 9,h 2 8,h 3 7,h 4 6,h 5 5,h 6 4,h 7 3,h 8 2,h 9 1,h 10 0]

theorem test11 {t : ℝ} (hl : 159/400 ≤ t) (hu : t ≤ 9/20) :
    At t (41/959) 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have hf : factor 0 = 128/1000 := by norm_num [factor,E]
  apply Joint.planar ht
  · unfold mixed E; norm_num; positivity
  · simp only [charge,bound,slope,cost,hf,A,E,a,w,mixed]
    linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
  · simp only [charge,base,line,bound,slope,cost,hf,mixed,root,A,B,E,F,H,a,β,C,w]
    linarith only [h 0 10,h 1 9,h 2 8,h 3 7,h 4 6,h 5 5,h 6 4,h 7 3,h 8 2,h 9 1,h 10 0]

theorem test20 {t : ℝ} (hl : 9/20 ≤ t) (hu : t ≤ 51/100) :
    At t (0) 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have hf : factor 0 = 128/1000 := by norm_num [factor,E]
  apply Joint.planar ht
  · unfold mixed E; norm_num; positivity
  · simp only [charge,bound,slope,cost,hf,A,E,a,w,mixed]
    linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
  · simp only [charge,base,line,bound,slope,cost,hf,mixed,root,A,B,E,F,H,a,β,C,w]
    linarith only [h 0 10,h 1 9,h 2 8,h 3 7,h 4 6,h 5 5,h 6 4,h 7 3,h 8 2,h 9 1,h 10 0]

theorem test21 {t : ℝ} (hl : 9/20 ≤ t) (hu : t ≤ 51/100) :
    At t (17/483) 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have hf : factor 0 = 128/1000 := by norm_num [factor,E]
  apply Joint.planar ht
  · unfold mixed E; norm_num; positivity
  · simp only [charge,bound,slope,cost,hf,A,E,a,w,mixed]
    linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
  · simp only [charge,base,line,bound,slope,cost,hf,mixed,root,A,B,E,F,H,a,β,C,w]
    linarith only [h 0 10,h 1 9,h 2 8,h 3 7,h 4 6,h 5 5,h 6 4,h 7 3,h 8 2,h 9 1,h 10 0]

theorem test30 {t : ℝ} (hl : 51/100 ≤ t) (hu : t ≤ 281/500) :
    At t (0) 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have hf : factor 0 = 128/1000 := by norm_num [factor,E]
  apply Joint.planar ht
  · unfold mixed E; norm_num; positivity
  · simp only [charge,bound,slope,cost,hf,A,E,a,w,mixed]
    linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
  · simp only [charge,base,line,bound,slope,cost,hf,mixed,root,A,B,E,F,H,a,β,C,w]
    linarith only [h 0 10,h 1 9,h 2 8,h 3 7,h 4 6,h 5 5,h 6 4,h 7 3,h 8 2,h 9 1,h 10 0]

theorem test31 {t : ℝ} (hl : 51/100 ≤ t) (hu : t ≤ 281/500) :
    At t (7/243) 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have hf : factor 0 = 128/1000 := by norm_num [factor,E]
  apply Joint.planar ht
  · unfold mixed E; norm_num; positivity
  · simp only [charge,bound,slope,cost,hf,A,E,a,w,mixed]
    linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
  · simp only [charge,base,line,bound,slope,cost,hf,mixed,root,A,B,E,F,H,a,β,C,w]
    linarith only [h 0 10,h 1 9,h 2 8,h 3 7,h 4 6,h 5 5,h 6 4,h 7 3,h 8 2,h 9 1,h 10 0]

end Strichartz.Schmidt.Replace
