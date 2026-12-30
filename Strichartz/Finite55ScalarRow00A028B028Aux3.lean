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
theorem residual_3 : ∀ i : Y,G ⟨3,by decide⟩ i=(M:ℤ)*χ ⟨3,by decide⟩ i-
    integerOp 28 28 (field ⟨3,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_3 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨3,by decide⟩) i j)*((gval ⟨3,by decide⟩) i j))) = (1540974019189485862013558816123173669035185067358926532656:ℤ) := by decide +kernel
theorem norm_3 : ipair 28 28 A (G ⟨3,by decide⟩) (G ⟨3,by decide⟩)=(1540974019189485862013558816123173669035185067358926532656:ℤ) :=
  (product_box (gval ⟨3,by decide⟩) (gval ⟨3,by decide⟩)).trans norm_checked_3
theorem cross_checked_3 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨3,by decide⟩) i j)*(hval i j))) = (0:ℤ) := by decide +kernel
theorem cross_3 : ipair 28 28 A (G ⟨3,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨3,by decide⟩) hval).trans cross_checked_3
theorem trace_3 : (B:ℤ)*ipair 28 28 A (G ⟨3,by decide⟩) (G ⟨3,by decide⟩)≤(tr ⟨3,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨3,by decide⟩) := by
  rw [norm_3]
  decide +kernel
theorem err_3 : 8*(ipair 28 28 A (G ⟨3,by decide⟩) H-(M:ℤ)*β ⟨3,by decide⟩*P ⟨3,by decide⟩)^2≤(err ⟨3,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨3,by decide⟩) := by
  rw [cross_3]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
