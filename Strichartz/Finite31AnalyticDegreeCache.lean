module

public import Strichartz.Finite31AnalyticBinCache
import all Strichartz.Finite31AnalyticBinCache

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The degree-only scalar test using certified arithmetic tables. -/
namespace Strichartz.Med.Finite31
open Finite30 Free.Stability.Hermite
set_option maxHeartbeats 1000000

def cachedDegreeCheck (r : Row) (L H : ℕ → ℤ) (a b : ℕ)
    (c : List ℕ) (w : List ℤ) : Bool :=
  decide (0<fastFee r a b) &&
    degreeColumnCheck (cachedBin (a+b) (a+b) (a+b) c c c w)
      a b (fastFee r a b) (degreeCost r L H (a+b))

theorem central_of_cachedDegree (r : Row) (hr : r.check=true)
    (L H : ℕ → ℤ) (hLH : DegreeLowers r L H) (a b N : ℕ)
    (ha : 2≤a) (hb : 2≤b) (hn : 5≤a+b) (c : List ℕ) (w : List ℤ)
    (hc : chooseTableCheck (a+b) c=true) (hw : wordTableCheck (a+b) w=true)
    (h : cachedDegreeCheck r L H a b c w=true) :
    central (bin N) (exportData r) a b=true := by
  have hh := Bool.and_eq_true_iff.mp h
  have he : 0<fastFee r a b := of_decide_eq_true hh.1
  have hd := hh.2
  rw [cachedBin_eq (a+b) (a+b) (a+b) c c c w hc hc hc hw] at hd
  exact central_of_degree r hr L H hLH N a b ha hb hn he hd

theorem rect_of_cachedDegree (r : Row) (hr : r.check=true)
    (L H : ℕ → ℤ) (hLH : DegreeLowers r L H) (a b : ℕ)
    (ha : 2≤a) (hb : 2≤b) (hn : 15≤a+b) (c : List ℕ) (w : List ℤ)
    (hc : chooseTableCheck (a+b) c=true) (hw : wordTableCheck (a+b) w=true)
    (h : cachedDegreeCheck r L H a b c w=true) : r.Rect a b :=
  central_sound r a b 208 hr hn
    (central_of_cachedDegree r hr L H hLH a b 208 ha hb (by omega) c w hc hw h)

end Strichartz.Med.Finite31
