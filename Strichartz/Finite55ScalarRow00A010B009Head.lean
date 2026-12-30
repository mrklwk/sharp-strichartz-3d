module

public import Strichartz.Finite55ScalarRow00A010B009Setup
import all Strichartz.Finite55ScalarRow00A010B009Setup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Scalar55.Row0_10_9
open Finset Free.Stability.Hermite Strichartz.Bareiss.Finite31 Strichartz.Bareiss.Finite46
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44
open Strichartz.Med.Local55
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
theorem main_residual : ∀ i : Y,H i=(M:ℤ)*χ₀ i+(∑ e,P e*χ e i)-
    integerOp 10 9 field₀ i.1 i.2 := by decide +kernel
theorem main_norm_checked : Medium.total 11 (fun i => Medium.total 10 (fun j => (weighted i j:ℤ)*(hval i j)*(hval i j))) = (533728563273144283703254962948148:ℤ) := by decide +kernel
theorem main_norm : ipair 10 9 A H H=(533728563273144283703254962948148:ℤ) :=
  (product_box hval hval).trans main_norm_checked
theorem cost : ipair 10 9 A H H+(∑ e,(err e:ℤ))≤(M:ℤ)^2*β₀+∑ e,(β e:ℤ)*P e^2 := by
  rw [main_norm]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_10_9
