module

public import Strichartz.SphMatch
import all Strichartz.SphMatch
public import Strichartz.SphVerifyLow
import all Strichartz.SphVerifyLow
public import Strichartz.SphVerifyMix
import all Strichartz.SphVerifyMix
public import Strichartz.SphVerifyHigh
import all Strichartz.SphVerifyHigh
public import Strichartz.SphVerifyUpper
import all Strichartz.SphVerifyUpper
public import Strichartz.SphVerifyLast
import all Strichartz.SphVerifyLast

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The full degree-27 comparison -/
noncomputable section
namespace Strichartz.Free.Gauss
open Tensor Zonal

namespace Zonal

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
theorem prices_ok : Cost.Data.bids.all checkPrice = true := by
  simp only [Cost.Data.bids,List.flatten_cons,List.flatten_nil,List.all_append,
    List.all_nil,Bool.and_true,
    fees0,fees1,fees2,fees3,fees4,fees5,fees6,fees7,
    fees8,fees9,fees10,fees11,fees12,fees13,fees14,fees15,
    fees16,fees17,fees18,fees19,fees20,fees21,fees22,fees23,
    fees24,fees25,fees26,fees27,fees28,fees29,fees30,fees31,
    fees32,fees33,fees34,fees35,fees36,fees37,fees38,fees39,
    fees40,fees41,fees42,fees43]

end Zonal

namespace PolynomialTest

theorem degree27 (S : Finset R3) (z : R3 → ℂ)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im)) :
    LowBound S z 27 := low27 sphereMean S z prices_ok hr hi

theorem finite_test : FiniteTest :=
  finite_iff_grid.mpr (fun z hr hi => degree27 grid z hr hi)

theorem low_tests : LowTests := finite_iff_low.mp finite_test

end PolynomialTest
end Strichartz.Free.Gauss
