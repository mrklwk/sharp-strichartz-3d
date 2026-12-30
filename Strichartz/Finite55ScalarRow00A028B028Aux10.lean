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
theorem residual_10 : ∀ i : Y,G ⟨10,by decide⟩ i=(M:ℤ)*χ ⟨10,by decide⟩ i-
    integerOp 28 28 (field ⟨10,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_10 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨10,by decide⟩) i j)*((gval ⟨10,by decide⟩) i j))) = (76483516545258448259862847677532922355245004964196617124400:ℤ) := by decide +kernel
theorem norm_10 : ipair 28 28 A (G ⟨10,by decide⟩) (G ⟨10,by decide⟩)=(76483516545258448259862847677532922355245004964196617124400:ℤ) :=
  (product_box (gval ⟨10,by decide⟩) (gval ⟨10,by decide⟩)).trans norm_checked_10
theorem cross_checked_10 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨10,by decide⟩) i j)*(hval i j))) = (865254107316043423028418083108846723940792561301184:ℤ) := by decide +kernel
theorem cross_10 : ipair 28 28 A (G ⟨10,by decide⟩) H=(865254107316043423028418083108846723940792561301184:ℤ) :=
  (product_box (gval ⟨10,by decide⟩) hval).trans cross_checked_10
theorem trace_10 : (B:ℤ)*ipair 28 28 A (G ⟨10,by decide⟩) (G ⟨10,by decide⟩)≤(tr ⟨10,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨10,by decide⟩) := by
  rw [norm_10]
  decide +kernel
theorem err_10 : 8*(ipair 28 28 A (G ⟨10,by decide⟩) H-(M:ℤ)*β ⟨10,by decide⟩*P ⟨10,by decide⟩)^2≤(err ⟨10,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨10,by decide⟩) := by
  rw [cross_10]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
