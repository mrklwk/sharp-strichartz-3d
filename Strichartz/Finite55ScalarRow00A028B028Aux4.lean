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
theorem residual_4 : ∀ i : Y,G ⟨4,by decide⟩ i=(M:ℤ)*χ ⟨4,by decide⟩ i-
    integerOp 28 28 (field ⟨4,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_4 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨4,by decide⟩) i j)*((gval ⟨4,by decide⟩) i j))) = (3562170161987857539541926574409891483862078030274817693184:ℤ) := by decide +kernel
theorem norm_4 : ipair 28 28 A (G ⟨4,by decide⟩) (G ⟨4,by decide⟩)=(3562170161987857539541926574409891483862078030274817693184:ℤ) :=
  (product_box (gval ⟨4,by decide⟩) (gval ⟨4,by decide⟩)).trans norm_checked_4
theorem cross_checked_4 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨4,by decide⟩) i j)*(hval i j))) = (203769078038516385449606429473516017912593838368512:ℤ) := by decide +kernel
theorem cross_4 : ipair 28 28 A (G ⟨4,by decide⟩) H=(203769078038516385449606429473516017912593838368512:ℤ) :=
  (product_box (gval ⟨4,by decide⟩) hval).trans cross_checked_4
theorem trace_4 : (B:ℤ)*ipair 28 28 A (G ⟨4,by decide⟩) (G ⟨4,by decide⟩)≤(tr ⟨4,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨4,by decide⟩) := by
  rw [norm_4]
  decide +kernel
theorem err_4 : 8*(ipair 28 28 A (G ⟨4,by decide⟩) H-(M:ℤ)*β ⟨4,by decide⟩*P ⟨4,by decide⟩)^2≤(err ⟨4,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨4,by decide⟩) := by
  rw [cross_4]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
