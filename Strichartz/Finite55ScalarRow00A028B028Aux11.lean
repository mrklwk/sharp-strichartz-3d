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
theorem residual_11 : ∀ i : Y,G ⟨11,by decide⟩ i=(M:ℤ)*χ ⟨11,by decide⟩ i-
    integerOp 28 28 (field ⟨11,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_11 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨11,by decide⟩) i j)*((gval ⟨11,by decide⟩) i j))) = (148756442613032564552716314763098692321578908101214412945984:ℤ) := by decide +kernel
theorem norm_11 : ipair 28 28 A (G ⟨11,by decide⟩) (G ⟨11,by decide⟩)=(148756442613032564552716314763098692321578908101214412945984:ℤ) :=
  (product_box (gval ⟨11,by decide⟩) (gval ⟨11,by decide⟩)).trans norm_checked_11
theorem cross_checked_11 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨11,by decide⟩) i j)*(hval i j))) = (0:ℤ) := by decide +kernel
theorem cross_11 : ipair 28 28 A (G ⟨11,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨11,by decide⟩) hval).trans cross_checked_11
theorem trace_11 : (B:ℤ)*ipair 28 28 A (G ⟨11,by decide⟩) (G ⟨11,by decide⟩)≤(tr ⟨11,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨11,by decide⟩) := by
  rw [norm_11]
  decide +kernel
theorem err_11 : 8*(ipair 28 28 A (G ⟨11,by decide⟩) H-(M:ℤ)*β ⟨11,by decide⟩*P ⟨11,by decide⟩)^2≤(err ⟨11,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨11,by decide⟩) := by
  rw [cross_11]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
