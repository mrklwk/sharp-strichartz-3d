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
theorem residual_6 : ∀ i : Y,G ⟨6,by decide⟩ i=(M:ℤ)*χ ⟨6,by decide⟩ i-
    integerOp 28 28 (field ⟨6,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_6 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨6,by decide⟩) i j)*((gval ⟨6,by decide⟩) i j))) = (9856549527867134960222058596387275599965603918472441360336:ℤ) := by decide +kernel
theorem norm_6 : ipair 28 28 A (G ⟨6,by decide⟩) (G ⟨6,by decide⟩)=(9856549527867134960222058596387275599965603918472441360336:ℤ) :=
  (product_box (gval ⟨6,by decide⟩) (gval ⟨6,by decide⟩)).trans norm_checked_6
theorem cross_checked_6 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨6,by decide⟩) i j)*(hval i j))) = (0:ℤ) := by decide +kernel
theorem cross_6 : ipair 28 28 A (G ⟨6,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨6,by decide⟩) hval).trans cross_checked_6
theorem trace_6 : (B:ℤ)*ipair 28 28 A (G ⟨6,by decide⟩) (G ⟨6,by decide⟩)≤(tr ⟨6,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨6,by decide⟩) := by
  rw [norm_6]
  decide +kernel
theorem err_6 : 8*(ipair 28 28 A (G ⟨6,by decide⟩) H-(M:ℤ)*β ⟨6,by decide⟩*P ⟨6,by decide⟩)^2≤(err ⟨6,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨6,by decide⟩) := by
  rw [cross_6]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
