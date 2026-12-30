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
theorem residual_12 : ∀ i : Y,G ⟨12,by decide⟩ i=(M:ℤ)*χ ⟨12,by decide⟩ i-
    integerOp 28 28 (field ⟨12,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_12 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨12,by decide⟩) i j)*((gval ⟨12,by decide⟩) i j))) = (148756442613032564552716806270834995202516162603527998042824:ℤ) := by decide +kernel
theorem norm_12 : ipair 28 28 A (G ⟨12,by decide⟩) (G ⟨12,by decide⟩)=(148756442613032564552716806270834995202516162603527998042824:ℤ) :=
  (product_box (gval ⟨12,by decide⟩) (gval ⟨12,by decide⟩)).trans norm_checked_12
theorem cross_checked_12 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨12,by decide⟩) i j)*(hval i j))) = (0:ℤ) := by decide +kernel
theorem cross_12 : ipair 28 28 A (G ⟨12,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨12,by decide⟩) hval).trans cross_checked_12
theorem trace_12 : (B:ℤ)*ipair 28 28 A (G ⟨12,by decide⟩) (G ⟨12,by decide⟩)≤(tr ⟨12,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨12,by decide⟩) := by
  rw [norm_12]
  decide +kernel
theorem err_12 : 8*(ipair 28 28 A (G ⟨12,by decide⟩) H-(M:ℤ)*β ⟨12,by decide⟩*P ⟨12,by decide⟩)^2≤(err ⟨12,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨12,by decide⟩) := by
  rw [cross_12]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
