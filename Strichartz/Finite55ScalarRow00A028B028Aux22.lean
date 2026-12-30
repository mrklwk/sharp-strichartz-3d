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
theorem residual_22 : ∀ i : Y,G ⟨22,by decide⟩ i=(M:ℤ)*χ ⟨22,by decide⟩ i-
    integerOp 28 28 (field ⟨22,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_22 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨22,by decide⟩) i j)*((gval ⟨22,by decide⟩) i j))) = (256161172377443463658002168804101317730848273662588833171232:ℤ) := by decide +kernel
theorem norm_22 : ipair 28 28 A (G ⟨22,by decide⟩) (G ⟨22,by decide⟩)=(256161172377443463658002168804101317730848273662588833171232:ℤ) :=
  (product_box (gval ⟨22,by decide⟩) (gval ⟨22,by decide⟩)).trans norm_checked_22
theorem cross_checked_22 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨22,by decide⟩) i j)*(hval i j))) = (1332353088977414259239530950576458620264875209657120:ℤ) := by decide +kernel
theorem cross_22 : ipair 28 28 A (G ⟨22,by decide⟩) H=(1332353088977414259239530950576458620264875209657120:ℤ) :=
  (product_box (gval ⟨22,by decide⟩) hval).trans cross_checked_22
theorem trace_22 : (B:ℤ)*ipair 28 28 A (G ⟨22,by decide⟩) (G ⟨22,by decide⟩)≤(tr ⟨22,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨22,by decide⟩) := by
  rw [norm_22]
  decide +kernel
theorem err_22 : 8*(ipair 28 28 A (G ⟨22,by decide⟩) H-(M:ℤ)*β ⟨22,by decide⟩*P ⟨22,by decide⟩)^2≤(err ⟨22,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨22,by decide⟩) := by
  rw [cross_22]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
