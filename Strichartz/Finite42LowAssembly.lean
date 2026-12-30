module

public import Strichartz.PlanarFinal
import all Strichartz.PlanarFinal
public import Strichartz.TinyLow
import all Strichartz.TinyLow
public import Strichartz.Finite30Low06Row00B00
import all Strichartz.Finite30Low06Row00B00
public import Strichartz.Finite30Low06Row00B01
import all Strichartz.Finite30Low06Row00B01
public import Strichartz.Finite30Low06Row00B02
import all Strichartz.Finite30Low06Row00B02
public import Strichartz.Finite30Low06Row00B03
import all Strichartz.Finite30Low06Row00B03
public import Strichartz.Finite30Low06Row10B00
import all Strichartz.Finite30Low06Row10B00
public import Strichartz.Finite30Low06Row10B01
import all Strichartz.Finite30Low06Row10B01
public import Strichartz.Finite30Low06Row10B02
import all Strichartz.Finite30Low06Row10B02
public import Strichartz.Finite30Low06Row10B03
import all Strichartz.Finite30Low06Row10B03

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A low-degree assembly which does not import certificates for unused rows. -/
namespace Strichartz.Free.Stability.Hermite.Squares

theorem Good.of_cached42 {j a b : ℕ} (h : cachedAt j a b=true) : Good j a b := by
  apply Good.of_test
  simpa only [cachedAt,Bareiss.cachedQ_eq,Data.test] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem low_degree_4_two_rows42 {j b : ℕ} (hj : j=0 ∨ j=10) (hb : b≤2) :
    cachedAt j (4-b) b=true := by
  rcases hj with rfl|rfl <;> interval_cases b <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem low_degree_5_two_rows42 {j b : ℕ} (hj : j=0 ∨ j=10) (hb : b≤2) :
    cachedAt j (5-b) b=true := by
  rcases hj with rfl|rfl <;> interval_cases b <;> decide +kernel

theorem low_degree_6_two_rows42 {j b : ℕ} (hj : j=0 ∨ j=10) (hb : b≤3) :
    cachedAt j (6-b) b=true := by
  rcases hj with rfl|rfl
  · interval_cases b
    · exact Finite30.Low_0_6_0.checked
    · exact Finite30.Low_0_5_1.checked
    · exact Finite30.Low_0_4_2.checked
    · exact Finite30.Low_0_3_3.checked
  · interval_cases b
    · exact Finite30.Low_10_6_0.checked
    · exact Finite30.Low_10_5_1.checked
    · exact Finite30.Low_10_4_2.checked
    · exact Finite30.Low_10_3_3.checked

theorem good_through_six42 {j a b : ℕ} (hj : j<11) (hrow : j=0 ∨ j=10) (hba : b≤a) (hn : a+b≤6) :
    Good j a b := by
  by_cases hs : a+b≤3
  · exact through_good (low j hj) hba hs
  have use (d : ℕ) (hd : a+b=d) (h : cachedAt j (d-b) b=true) : Good j a b := by
    have ha : d-b=a := by omega
    exact Good.of_cached42 (by simpa only [ha] using h)
  have hd : a+b=4 ∨ a+b=5 ∨ a+b=6 := by omega
  rcases hd with hd|hd|hd
  · exact use 4 hd (low_degree_4_two_rows42 hrow (by omega))
  · exact use 5 hd (low_degree_5_two_rows42 hrow (by omega))
  · exact use 6 hd (low_degree_6_two_rows42 hrow (by omega))

theorem tiny_of_seven42 (j : Fin 11) (hrow : j.val=0 ∨ j.val=10)
    (h : ∀ a b : ℕ, b≤a → 7≤a+b → a+b≤14 → Good j.val a b) :
    (row j.val).Tiny := by
  apply tiny_of_ordered
  intro a b hba hn
  by_cases hlo : a+b≤6
  · exact good_through_six42 j.isLt hrow hba hlo
  · exact h a b hba (by omega) hn

end Strichartz.Free.Stability.Hermite.Squares
