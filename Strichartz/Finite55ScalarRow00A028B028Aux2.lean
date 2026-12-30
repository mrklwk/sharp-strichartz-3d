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
theorem residual_2 : ∀ i : Y,G ⟨2,by decide⟩ i=(M:ℤ)*χ ⟨2,by decide⟩ i-
    integerOp 28 28 (field ⟨2,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_2 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨2,by decide⟩) i j)*((gval ⟨2,by decide⟩) i j))) = (1540974019189485862013560477964281014897655775214222392808:ℤ) := by decide +kernel
theorem norm_2 : ipair 28 28 A (G ⟨2,by decide⟩) (G ⟨2,by decide⟩)=(1540974019189485862013560477964281014897655775214222392808:ℤ) :=
  (product_box (gval ⟨2,by decide⟩) (gval ⟨2,by decide⟩)).trans norm_checked_2
theorem cross_checked_2 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨2,by decide⟩) i j)*(hval i j))) = (0:ℤ) := by decide +kernel
theorem cross_2 : ipair 28 28 A (G ⟨2,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨2,by decide⟩) hval).trans cross_checked_2
theorem trace_2 : (B:ℤ)*ipair 28 28 A (G ⟨2,by decide⟩) (G ⟨2,by decide⟩)≤(tr ⟨2,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨2,by decide⟩) := by
  rw [norm_2]
  decide +kernel
theorem err_2 : 8*(ipair 28 28 A (G ⟨2,by decide⟩) H-(M:ℤ)*β ⟨2,by decide⟩*P ⟨2,by decide⟩)^2≤(err ⟨2,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨2,by decide⟩) := by
  rw [cross_2]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
