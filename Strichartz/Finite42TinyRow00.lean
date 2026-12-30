module

public import Strichartz.Finite42LowAssembly
import all Strichartz.Finite42LowAssembly
public import Strichartz.Finite30Low07Row00B00
import all Strichartz.Finite30Low07Row00B00
public import Strichartz.Finite30Low07Row00B01
import all Strichartz.Finite30Low07Row00B01
public import Strichartz.Finite30Low07Row00B02
import all Strichartz.Finite30Low07Row00B02
public import Strichartz.Finite30Low07Row00B03
import all Strichartz.Finite30Low07Row00B03
public import Strichartz.Finite42VectorLow08Row00B00
import all Strichartz.Finite42VectorLow08Row00B00
public import Strichartz.Finite42VectorLow08Row00B01
import all Strichartz.Finite42VectorLow08Row00B01
public import Strichartz.Finite42VectorLow08Row00B02
import all Strichartz.Finite42VectorLow08Row00B02
public import Strichartz.Finite42VectorLow08Row00B03
import all Strichartz.Finite42VectorLow08Row00B03
public import Strichartz.Finite42VectorLow08Row00B04
import all Strichartz.Finite42VectorLow08Row00B04
public import Strichartz.Finite42VectorLow09Row00B00
import all Strichartz.Finite42VectorLow09Row00B00
public import Strichartz.Finite42VectorLow09Row00B01
import all Strichartz.Finite42VectorLow09Row00B01
public import Strichartz.Finite42VectorLow09Row00B02
import all Strichartz.Finite42VectorLow09Row00B02
public import Strichartz.Finite42VectorLow09Row00B03
import all Strichartz.Finite42VectorLow09Row00B03
public import Strichartz.Finite42VectorLow09Row00B04
import all Strichartz.Finite42VectorLow09Row00B04
public import Strichartz.Finite42VectorLow10Row00B00
import all Strichartz.Finite42VectorLow10Row00B00
public import Strichartz.Finite42VectorLow10Row00B01
import all Strichartz.Finite42VectorLow10Row00B01
public import Strichartz.Finite42VectorLow10Row00B02
import all Strichartz.Finite42VectorLow10Row00B02
public import Strichartz.Finite42VectorLow10Row00B03
import all Strichartz.Finite42VectorLow10Row00B03
public import Strichartz.Finite42VectorLow10Row00B04
import all Strichartz.Finite42VectorLow10Row00B04
public import Strichartz.Finite42VectorLow10Row00B05
import all Strichartz.Finite42VectorLow10Row00B05
public import Strichartz.Finite42VectorLow11Row00B00
import all Strichartz.Finite42VectorLow11Row00B00
public import Strichartz.Finite42VectorLow11Row00B01
import all Strichartz.Finite42VectorLow11Row00B01
public import Strichartz.Finite42VectorLow11Row00B02
import all Strichartz.Finite42VectorLow11Row00B02
public import Strichartz.Finite42VectorLow11Row00B03
import all Strichartz.Finite42VectorLow11Row00B03
public import Strichartz.Finite42VectorLow11Row00B04
import all Strichartz.Finite42VectorLow11Row00B04
public import Strichartz.Finite42VectorLow11Row00B05
import all Strichartz.Finite42VectorLow11Row00B05
public import Strichartz.Finite31VectorLow12Row00B00
import all Strichartz.Finite31VectorLow12Row00B00
public import Strichartz.Finite31VectorLow12Row00B01
import all Strichartz.Finite31VectorLow12Row00B01
public import Strichartz.Finite31VectorLow12Row00B02
import all Strichartz.Finite31VectorLow12Row00B02
public import Strichartz.Finite31VectorLow12Row00B03
import all Strichartz.Finite31VectorLow12Row00B03
public import Strichartz.Finite31VectorLow12Row00B04
import all Strichartz.Finite31VectorLow12Row00B04
public import Strichartz.Finite31VectorLow12Row00B05
import all Strichartz.Finite31VectorLow12Row00B05
public import Strichartz.Finite31VectorLow12Row00B06
import all Strichartz.Finite31VectorLow12Row00B06
public import Strichartz.Finite42VectorLow13Row00B00
import all Strichartz.Finite42VectorLow13Row00B00
public import Strichartz.Finite42VectorLow13Row00B01
import all Strichartz.Finite42VectorLow13Row00B01
public import Strichartz.Finite42VectorLow13Row00B02
import all Strichartz.Finite42VectorLow13Row00B02
public import Strichartz.Finite42VectorLow13Row00B03
import all Strichartz.Finite42VectorLow13Row00B03
public import Strichartz.Finite31VectorLow13Row00B04
import all Strichartz.Finite31VectorLow13Row00B04
public import Strichartz.Finite31VectorLow13Row00B05
import all Strichartz.Finite31VectorLow13Row00B05
public import Strichartz.Finite31VectorLow13Row00B06
import all Strichartz.Finite31VectorLow13Row00B06
public import Strichartz.Finite31VectorLow14Row00B00
import all Strichartz.Finite31VectorLow14Row00B00
public import Strichartz.Finite31VectorLow14Row00B01
import all Strichartz.Finite31VectorLow14Row00B01
public import Strichartz.Finite31VectorLow14Row00B02
import all Strichartz.Finite31VectorLow14Row00B02
public import Strichartz.Finite31VectorLow14Row00B03
import all Strichartz.Finite31VectorLow14Row00B03
public import Strichartz.Finite31VectorLow14Row00B04
import all Strichartz.Finite31VectorLow14Row00B04
public import Strichartz.Finite31VectorLow14Row00B05
import all Strichartz.Finite31VectorLow14Row00B05
public import Strichartz.Finite31VectorLow14Row00B06
import all Strichartz.Finite31VectorLow14Row00B06
public import Strichartz.Finite42VectorLow14Row00B07
import all Strichartz.Finite42VectorLow14Row00B07

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Finite42
open Squares
theorem row00_late {a b : ℕ} (hba : b≤a) (hl : 7≤a+b) (hu : a+b≤14) : Good 0 a b := by
  have hd : a+b=7 ∨ a+b=8 ∨ a+b=9 ∨ a+b=10 ∨ a+b=11 ∨ a+b=12 ∨ a+b=13 ∨ a+b=14 := by omega
  rcases hd with hd|hd|hd|hd|hd|hd|hd|hd
  · have hb : b≤3 := by omega
    interval_cases b
    · have ha : a=7 := by omega
      subst a
      exact Finite30.Low_0_7_0.good
    · have ha : a=6 := by omega
      subst a
      exact Finite30.Low_0_6_1.good
    · have ha : a=5 := by omega
      subst a
      exact Finite30.Low_0_5_2.good
    · have ha : a=4 := by omega
      subst a
      exact Finite30.Low_0_4_3.good
  · have hb : b≤4 := by omega
    interval_cases b
    · have ha : a=8 := by omega
      subst a
      exact Finite42.VectorLow_0_8_0.good
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_0_7_1.good
    · have ha : a=6 := by omega
      subst a
      exact Finite42.VectorLow_0_6_2.good
    · have ha : a=5 := by omega
      subst a
      exact Finite42.VectorLow_0_5_3.good
    · have ha : a=4 := by omega
      subst a
      exact Finite42.VectorLow_0_4_4.good
  · have hb : b≤4 := by omega
    interval_cases b
    · have ha : a=9 := by omega
      subst a
      exact Finite42.VectorLow_0_9_0.good
    · have ha : a=8 := by omega
      subst a
      exact Finite42.VectorLow_0_8_1.good
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_0_7_2.good
    · have ha : a=6 := by omega
      subst a
      exact Finite42.VectorLow_0_6_3.good
    · have ha : a=5 := by omega
      subst a
      exact Finite42.VectorLow_0_5_4.good
  · have hb : b≤5 := by omega
    interval_cases b
    · have ha : a=10 := by omega
      subst a
      exact Finite42.VectorLow_0_10_0.good
    · have ha : a=9 := by omega
      subst a
      exact Finite42.VectorLow_0_9_1.good
    · have ha : a=8 := by omega
      subst a
      exact Finite42.VectorLow_0_8_2.good
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_0_7_3.good
    · have ha : a=6 := by omega
      subst a
      exact Finite42.VectorLow_0_6_4.good
    · have ha : a=5 := by omega
      subst a
      exact Finite42.VectorLow_0_5_5.good
  · have hb : b≤5 := by omega
    interval_cases b
    · have ha : a=11 := by omega
      subst a
      exact Finite42.VectorLow_0_11_0.good
    · have ha : a=10 := by omega
      subst a
      exact Finite42.VectorLow_0_10_1.good
    · have ha : a=9 := by omega
      subst a
      exact Finite42.VectorLow_0_9_2.good
    · have ha : a=8 := by omega
      subst a
      exact Finite42.VectorLow_0_8_3.good
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_0_7_4.good
    · have ha : a=6 := by omega
      subst a
      exact Finite42.VectorLow_0_6_5.good
  · have hb : b≤6 := by omega
    interval_cases b
    · have ha : a=12 := by omega
      subst a
      exact Finite31.VectorLow_0_12_0.good
    · have ha : a=11 := by omega
      subst a
      exact Finite31.VectorLow_0_11_1.good
    · have ha : a=10 := by omega
      subst a
      exact Finite31.VectorLow_0_10_2.good
    · have ha : a=9 := by omega
      subst a
      exact Finite31.VectorLow_0_9_3.good
    · have ha : a=8 := by omega
      subst a
      exact Finite31.VectorLow_0_8_4.good
    · have ha : a=7 := by omega
      subst a
      exact Finite31.VectorLow_0_7_5.good
    · have ha : a=6 := by omega
      subst a
      exact Finite31.VectorLow_0_6_6.good
  · have hb : b≤6 := by omega
    interval_cases b
    · have ha : a=13 := by omega
      subst a
      exact Finite42.VectorLow_0_13_0.good
    · have ha : a=12 := by omega
      subst a
      exact Finite42.VectorLow_0_12_1.good
    · have ha : a=11 := by omega
      subst a
      exact Finite42.VectorLow_0_11_2.good
    · have ha : a=10 := by omega
      subst a
      exact Finite42.VectorLow_0_10_3.good
    · have ha : a=9 := by omega
      subst a
      exact Finite31.VectorLow_0_9_4.good
    · have ha : a=8 := by omega
      subst a
      exact Finite31.VectorLow_0_8_5.good
    · have ha : a=7 := by omega
      subst a
      exact Finite31.VectorLow_0_7_6.good
  · have hb : b≤7 := by omega
    interval_cases b
    · have ha : a=14 := by omega
      subst a
      exact Finite31.VectorLow_0_14_0.good
    · have ha : a=13 := by omega
      subst a
      exact Finite31.VectorLow_0_13_1.good
    · have ha : a=12 := by omega
      subst a
      exact Finite31.VectorLow_0_12_2.good
    · have ha : a=11 := by omega
      subst a
      exact Finite31.VectorLow_0_11_3.good
    · have ha : a=10 := by omega
      subst a
      exact Finite31.VectorLow_0_10_4.good
    · have ha : a=9 := by omega
      subst a
      exact Finite31.VectorLow_0_9_5.good
    · have ha : a=8 := by omega
      subst a
      exact Finite31.VectorLow_0_8_6.good
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_0_7_7.good

theorem tiny_row00 : (row 0).Tiny :=
  Squares.tiny_of_seven42 ⟨0,by decide⟩ (by decide) (fun a b hba hl hu => row00_late hba hl hu)

#print axioms tiny_row00
end Strichartz.Free.Stability.Hermite.Finite42
