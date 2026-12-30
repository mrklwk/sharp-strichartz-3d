module

public import Strichartz.Finite42LowAssembly
import all Strichartz.Finite42LowAssembly
public import Strichartz.Finite42VectorLow07Row10B00
import all Strichartz.Finite42VectorLow07Row10B00
public import Strichartz.Finite42VectorLow07Row10B01
import all Strichartz.Finite42VectorLow07Row10B01
public import Strichartz.Finite42VectorLow07Row10B02
import all Strichartz.Finite42VectorLow07Row10B02
public import Strichartz.Finite42VectorLow07Row10B03
import all Strichartz.Finite42VectorLow07Row10B03
public import Strichartz.Finite42VectorLow08Row10B00
import all Strichartz.Finite42VectorLow08Row10B00
public import Strichartz.Finite42VectorLow08Row10B01
import all Strichartz.Finite42VectorLow08Row10B01
public import Strichartz.Finite42VectorLow08Row10B02
import all Strichartz.Finite42VectorLow08Row10B02
public import Strichartz.Finite42VectorLow08Row10B03
import all Strichartz.Finite42VectorLow08Row10B03
public import Strichartz.Finite42VectorLow08Row10B04
import all Strichartz.Finite42VectorLow08Row10B04
public import Strichartz.Finite42VectorLow09Row10B00
import all Strichartz.Finite42VectorLow09Row10B00
public import Strichartz.Finite42VectorLow09Row10B01
import all Strichartz.Finite42VectorLow09Row10B01
public import Strichartz.Finite42VectorLow09Row10B02
import all Strichartz.Finite42VectorLow09Row10B02
public import Strichartz.Finite42VectorLow09Row10B03
import all Strichartz.Finite42VectorLow09Row10B03
public import Strichartz.Finite42VectorLow09Row10B04
import all Strichartz.Finite42VectorLow09Row10B04
public import Strichartz.Finite42VectorLow10Row10B00
import all Strichartz.Finite42VectorLow10Row10B00
public import Strichartz.Finite42VectorLow10Row10B01
import all Strichartz.Finite42VectorLow10Row10B01
public import Strichartz.Finite42VectorLow10Row10B02
import all Strichartz.Finite42VectorLow10Row10B02
public import Strichartz.Finite42VectorLow10Row10B03
import all Strichartz.Finite42VectorLow10Row10B03
public import Strichartz.Finite42VectorLow10Row10B04
import all Strichartz.Finite42VectorLow10Row10B04
public import Strichartz.Finite42VectorLow10Row10B05
import all Strichartz.Finite42VectorLow10Row10B05
public import Strichartz.Finite42VectorLow11Row10B00
import all Strichartz.Finite42VectorLow11Row10B00
public import Strichartz.Finite42VectorLow11Row10B01
import all Strichartz.Finite42VectorLow11Row10B01
public import Strichartz.Finite42VectorLow11Row10B02
import all Strichartz.Finite42VectorLow11Row10B02
public import Strichartz.Finite42VectorLow11Row10B03
import all Strichartz.Finite42VectorLow11Row10B03
public import Strichartz.Finite42VectorLow11Row10B04
import all Strichartz.Finite42VectorLow11Row10B04
public import Strichartz.Finite42VectorLow11Row10B05
import all Strichartz.Finite42VectorLow11Row10B05
public import Strichartz.Finite42VectorLow12Row10B00
import all Strichartz.Finite42VectorLow12Row10B00
public import Strichartz.Finite42VectorLow12Row10B01
import all Strichartz.Finite42VectorLow12Row10B01
public import Strichartz.Finite42VectorLow12Row10B02
import all Strichartz.Finite42VectorLow12Row10B02
public import Strichartz.Finite42VectorLow12Row10B03
import all Strichartz.Finite42VectorLow12Row10B03
public import Strichartz.Finite42VectorLow12Row10B04
import all Strichartz.Finite42VectorLow12Row10B04
public import Strichartz.Finite42VectorLow12Row10B05
import all Strichartz.Finite42VectorLow12Row10B05
public import Strichartz.Finite42VectorLow12Row10B06
import all Strichartz.Finite42VectorLow12Row10B06
public import Strichartz.Finite42VectorLow13Row10B00
import all Strichartz.Finite42VectorLow13Row10B00
public import Strichartz.Finite42VectorLow13Row10B01
import all Strichartz.Finite42VectorLow13Row10B01
public import Strichartz.Finite42VectorLow13Row10B02
import all Strichartz.Finite42VectorLow13Row10B02
public import Strichartz.Finite42VectorLow13Row10B03
import all Strichartz.Finite42VectorLow13Row10B03
public import Strichartz.Finite42VectorLow13Row10B04
import all Strichartz.Finite42VectorLow13Row10B04
public import Strichartz.Finite42VectorLow13Row10B05
import all Strichartz.Finite42VectorLow13Row10B05
public import Strichartz.Finite42VectorLow13Row10B06
import all Strichartz.Finite42VectorLow13Row10B06
public import Strichartz.Finite42VectorLow14Row10B00
import all Strichartz.Finite42VectorLow14Row10B00
public import Strichartz.Finite42VectorLow14Row10B01
import all Strichartz.Finite42VectorLow14Row10B01
public import Strichartz.Finite42VectorLow14Row10B02
import all Strichartz.Finite42VectorLow14Row10B02
public import Strichartz.Finite42VectorLow14Row10B03
import all Strichartz.Finite42VectorLow14Row10B03
public import Strichartz.Finite42VectorLow14Row10B04
import all Strichartz.Finite42VectorLow14Row10B04
public import Strichartz.Finite42VectorLow14Row10B05
import all Strichartz.Finite42VectorLow14Row10B05
public import Strichartz.Finite42VectorLow14Row10B06
import all Strichartz.Finite42VectorLow14Row10B06
public import Strichartz.Finite42VectorLow14Row10B07
import all Strichartz.Finite42VectorLow14Row10B07

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Finite42
open Squares
theorem row10_late {a b : ℕ} (hba : b≤a) (hl : 7≤a+b) (hu : a+b≤14) : Good 10 a b := by
  have hd : a+b=7 ∨ a+b=8 ∨ a+b=9 ∨ a+b=10 ∨ a+b=11 ∨ a+b=12 ∨ a+b=13 ∨ a+b=14 := by omega
  rcases hd with hd|hd|hd|hd|hd|hd|hd|hd
  · have hb : b≤3 := by omega
    interval_cases b
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_10_7_0.good
    · have ha : a=6 := by omega
      subst a
      exact Finite42.VectorLow_10_6_1.good
    · have ha : a=5 := by omega
      subst a
      exact Finite42.VectorLow_10_5_2.good
    · have ha : a=4 := by omega
      subst a
      exact Finite42.VectorLow_10_4_3.good
  · have hb : b≤4 := by omega
    interval_cases b
    · have ha : a=8 := by omega
      subst a
      exact Finite42.VectorLow_10_8_0.good
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_10_7_1.good
    · have ha : a=6 := by omega
      subst a
      exact Finite42.VectorLow_10_6_2.good
    · have ha : a=5 := by omega
      subst a
      exact Finite42.VectorLow_10_5_3.good
    · have ha : a=4 := by omega
      subst a
      exact Finite42.VectorLow_10_4_4.good
  · have hb : b≤4 := by omega
    interval_cases b
    · have ha : a=9 := by omega
      subst a
      exact Finite42.VectorLow_10_9_0.good
    · have ha : a=8 := by omega
      subst a
      exact Finite42.VectorLow_10_8_1.good
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_10_7_2.good
    · have ha : a=6 := by omega
      subst a
      exact Finite42.VectorLow_10_6_3.good
    · have ha : a=5 := by omega
      subst a
      exact Finite42.VectorLow_10_5_4.good
  · have hb : b≤5 := by omega
    interval_cases b
    · have ha : a=10 := by omega
      subst a
      exact Finite42.VectorLow_10_10_0.good
    · have ha : a=9 := by omega
      subst a
      exact Finite42.VectorLow_10_9_1.good
    · have ha : a=8 := by omega
      subst a
      exact Finite42.VectorLow_10_8_2.good
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_10_7_3.good
    · have ha : a=6 := by omega
      subst a
      exact Finite42.VectorLow_10_6_4.good
    · have ha : a=5 := by omega
      subst a
      exact Finite42.VectorLow_10_5_5.good
  · have hb : b≤5 := by omega
    interval_cases b
    · have ha : a=11 := by omega
      subst a
      exact Finite42.VectorLow_10_11_0.good
    · have ha : a=10 := by omega
      subst a
      exact Finite42.VectorLow_10_10_1.good
    · have ha : a=9 := by omega
      subst a
      exact Finite42.VectorLow_10_9_2.good
    · have ha : a=8 := by omega
      subst a
      exact Finite42.VectorLow_10_8_3.good
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_10_7_4.good
    · have ha : a=6 := by omega
      subst a
      exact Finite42.VectorLow_10_6_5.good
  · have hb : b≤6 := by omega
    interval_cases b
    · have ha : a=12 := by omega
      subst a
      exact Finite42.VectorLow_10_12_0.good
    · have ha : a=11 := by omega
      subst a
      exact Finite42.VectorLow_10_11_1.good
    · have ha : a=10 := by omega
      subst a
      exact Finite42.VectorLow_10_10_2.good
    · have ha : a=9 := by omega
      subst a
      exact Finite42.VectorLow_10_9_3.good
    · have ha : a=8 := by omega
      subst a
      exact Finite42.VectorLow_10_8_4.good
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_10_7_5.good
    · have ha : a=6 := by omega
      subst a
      exact Finite42.VectorLow_10_6_6.good
  · have hb : b≤6 := by omega
    interval_cases b
    · have ha : a=13 := by omega
      subst a
      exact Finite42.VectorLow_10_13_0.good
    · have ha : a=12 := by omega
      subst a
      exact Finite42.VectorLow_10_12_1.good
    · have ha : a=11 := by omega
      subst a
      exact Finite42.VectorLow_10_11_2.good
    · have ha : a=10 := by omega
      subst a
      exact Finite42.VectorLow_10_10_3.good
    · have ha : a=9 := by omega
      subst a
      exact Finite42.VectorLow_10_9_4.good
    · have ha : a=8 := by omega
      subst a
      exact Finite42.VectorLow_10_8_5.good
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_10_7_6.good
  · have hb : b≤7 := by omega
    interval_cases b
    · have ha : a=14 := by omega
      subst a
      exact Finite42.VectorLow_10_14_0.good
    · have ha : a=13 := by omega
      subst a
      exact Finite42.VectorLow_10_13_1.good
    · have ha : a=12 := by omega
      subst a
      exact Finite42.VectorLow_10_12_2.good
    · have ha : a=11 := by omega
      subst a
      exact Finite42.VectorLow_10_11_3.good
    · have ha : a=10 := by omega
      subst a
      exact Finite42.VectorLow_10_10_4.good
    · have ha : a=9 := by omega
      subst a
      exact Finite42.VectorLow_10_9_5.good
    · have ha : a=8 := by omega
      subst a
      exact Finite42.VectorLow_10_8_6.good
    · have ha : a=7 := by omega
      subst a
      exact Finite42.VectorLow_10_7_7.good

theorem tiny_row10 : (row 10).Tiny :=
  Squares.tiny_of_seven42 ⟨10,by decide⟩ (by decide) (fun a b hba hl hu => row10_late hba hl hu)

#print axioms tiny_row10
end Strichartz.Free.Stability.Hermite.Finite42
