module

public import Strichartz.Finite55ScalarRow00A028B028Setup
import all Strichartz.Finite55ScalarRow00A028B028Setup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Scalar55.Row0_28_28
open Finset Free.Stability.Hermite Strichartz.Bareiss.Finite31 Strichartz.Bareiss.Finite46
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44
open Strichartz.Med.Local55
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
theorem residual_19 : ∀ i : Y,G ⟨19,by decide⟩ i=(M:ℤ)*χ ⟨19,by decide⟩ i-
    integerOp 28 28 (field ⟨19,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_19 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨19,by decide⟩) i j)*((gval ⟨19,by decide⟩) i j))) = (713391636220836692828413970227150966474884739741183108755648:ℤ) := by decide +kernel
theorem norm_19 : ipair 28 28 A (G ⟨19,by decide⟩) (G ⟨19,by decide⟩)=(713391636220836692828413970227150966474884739741183108755648:ℤ) :=
  (product_box (gval ⟨19,by decide⟩) (gval ⟨19,by decide⟩)).trans norm_checked_19
theorem cross_checked_19 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨19,by decide⟩) i j)*(hval i j))) = (2485714289662387881961256011686966096672875075450832:ℤ) := by decide +kernel
theorem cross_19 : ipair 28 28 A (G ⟨19,by decide⟩) H=(2485714289662387881961256011686966096672875075450832:ℤ) :=
  (product_box (gval ⟨19,by decide⟩) hval).trans cross_checked_19
theorem trace_19 : (B:ℤ)*ipair 28 28 A (G ⟨19,by decide⟩) (G ⟨19,by decide⟩)≤(tr ⟨19,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨19,by decide⟩) := by
  rw [norm_19]
  decide +kernel
theorem err_19 : 8*(ipair 28 28 A (G ⟨19,by decide⟩) H-(M:ℤ)*β ⟨19,by decide⟩*P ⟨19,by decide⟩)^2≤(err ⟨19,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨19,by decide⟩) := by
  rw [cross_19]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
