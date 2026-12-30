module

public import Strichartz.OuterProject
import all Strichartz.OuterProject
public import Strichartz.OuterBand0
import all Strichartz.OuterBand0
public import Strichartz.OuterBand1
import all Strichartz.OuterBand1
public import Strichartz.OuterBand2
import all Strichartz.OuterBand2
public import Strichartz.OuterBand3
import all Strichartz.OuterBand3
public import Strichartz.OuterBand4
import all Strichartz.OuterBand4
public import Strichartz.OuterBand5
import all Strichartz.OuterBand5
public import Strichartz.OuterBand6
import all Strichartz.OuterBand6
public import Strichartz.OuterBand7
import all Strichartz.OuterBand7
public import Strichartz.OuterBand8
import all Strichartz.OuterBand8
public import Strichartz.OuterBand9
import all Strichartz.OuterBand9
public import Strichartz.OuterBand10
import all Strichartz.OuterBand10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! All the outer planar stability tests. -/
namespace Strichartz.Free.Stability.Hermite.Outer

set_option maxHeartbeats 1000000

theorem valid0 : Valid (row 0) plan0 band0 := by decide +kernel

theorem strip0 : Strip plan0 (row 0) band0 := by
  intro n b hn hu ha hb
  change 208 ≤ n at hn
  change n < 312 at hu
  by_cases h : n < 224
  · exact from_batch hit0_208 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 240
  · exact from_batch hit0_224 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 256
  · exact from_batch hit0_240 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 272
  · exact from_batch hit0_256 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 288
  · exact from_batch hit0_272 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 304
  · exact from_batch hit0_288 (by omega) (by omega) (by omega) ha hb
  exact from_batch hit0_304 (by omega) (by omega) (by omega) ha hb

theorem valid1 : Valid (row 1) plan1 band1 := by decide +kernel

theorem strip1 : Strip plan1 (row 1) band1 := by
  intro n b hn hu ha hb
  change 176 ≤ n at hn
  change n < 266 at hu
  by_cases h : n < 192
  · exact from_batch hit1_176 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 208
  · exact from_batch hit1_192 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 224
  · exact from_batch hit1_208 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 240
  · exact from_batch hit1_224 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 256
  · exact from_batch hit1_240 (by omega) (by omega) (by omega) ha hb
  exact from_batch hit1_256 (by omega) (by omega) (by omega) ha hb

theorem valid2 : Valid (row 2) plan2 band2 := by decide +kernel

theorem strip2 : Strip plan2 (row 2) band2 := by
  intro n b hn hu ha hb
  change 184 ≤ n at hn
  change n < 184 at hu
  omega

theorem valid3 : Valid (row 3) plan3 band3 := by decide +kernel

theorem strip3 : Strip plan3 (row 3) band3 := by
  intro n b hn hu ha hb
  change 136 ≤ n at hn
  change n < 136 at hu
  omega

theorem valid4 : Valid (row 4) plan4 band4 := by decide +kernel

theorem strip4 : Strip plan4 (row 4) band4 := by
  intro n b hn hu ha hb
  change 116 ≤ n at hn
  change n < 116 at hu
  omega

theorem valid5 : Valid (row 5) plan5 band5 := by decide +kernel

theorem strip5 : Strip plan5 (row 5) band5 := by
  intro n b hn hu ha hb
  change 148 ≤ n at hn
  change n < 232 at hu
  by_cases h : n < 164
  · exact from_batch hit5_148 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 180
  · exact from_batch hit5_164 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 196
  · exact from_batch hit5_180 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 212
  · exact from_batch hit5_196 (by omega) (by omega) (by omega) ha hb
  by_cases h : n < 228
  · exact from_batch hit5_212 (by omega) (by omega) (by omega) ha hb
  exact from_batch hit5_228 (by omega) (by omega) (by omega) ha hb

theorem valid6 : Valid (row 6) plan6 band6 := by decide +kernel

theorem strip6 : Strip plan6 (row 6) band6 := by
  intro n b hn hu ha hb
  change 104 ≤ n at hn
  change n < 104 at hu
  omega

theorem valid7 : Valid (row 7) plan7 band7 := by decide +kernel

theorem strip7 : Strip plan7 (row 7) band7 := by
  intro n b hn hu ha hb
  change 96 ≤ n at hn
  change n < 96 at hu
  omega

theorem valid8 : Valid (row 8) plan8 band8 := by decide +kernel

theorem strip8 : Strip plan8 (row 8) band8 := by
  intro n b hn hu ha hb
  change 96 ≤ n at hn
  change n < 96 at hu
  omega

theorem valid9 : Valid (row 9) plan9 band9 := by decide +kernel

theorem strip9 : Strip plan9 (row 9) band9 := by
  intro n b hn hu ha hb
  change 96 ≤ n at hn
  change n < 96 at hu
  omega

theorem valid10 : Valid (row 10) plan10 band10 := by decide +kernel

theorem strip10 : Strip plan10 (row 10) band10 := by
  intro n b hn hu ha hb
  change 96 ≤ n at hn
  change n < 96 at hu
  omega

theorem all_rows (j : ℕ) (hj : j < 11) : (row j).Outer := by
  interval_cases j
  · exact outer (checked 0 hj) valid0 verified0 strip0
  · exact outer (checked 1 hj) valid1 verified1 strip1
  · exact outer (checked 2 hj) valid2 verified2 strip2
  · exact outer (checked 3 hj) valid3 verified3 strip3
  · exact outer (checked 4 hj) valid4 verified4 strip4
  · exact outer (checked 5 hj) valid5 verified5 strip5
  · exact outer (checked 6 hj) valid6 verified6 strip6
  · exact outer (checked 7 hj) valid7 verified7 strip7
  · exact outer (checked 8 hj) valid8 verified8 strip8
  · exact outer (checked 9 hj) valid9 verified9 strip9
  · exact outer (checked 10 hj) valid10 verified10 strip10

end Strichartz.Free.Stability.Hermite.Outer
