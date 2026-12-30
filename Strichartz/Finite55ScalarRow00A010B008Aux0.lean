module

public import Strichartz.Finite55ScalarRow00A010B008Setup
import all Strichartz.Finite55ScalarRow00A010B008Setup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Scalar55.Row0_10_8
open Finset Free.Stability.Hermite Strichartz.Bareiss.Finite31 Strichartz.Bareiss.Finite46
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44
open Strichartz.Med.Local55
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
theorem residual_0 : ∀ i : Y,G ⟨0,by decide⟩ i=(M:ℤ)*χ ⟨0,by decide⟩ i-
    integerOp 10 8 (field ⟨0,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_0 : Medium.total 11 (fun i => Medium.total 9 (fun j => (weighted i j:ℤ)*((gval ⟨0,by decide⟩) i j)*((gval ⟨0,by decide⟩) i j))) = (151982897591039338164256009637084480:ℤ) := by decide +kernel
theorem norm_0 : ipair 10 8 A (G ⟨0,by decide⟩) (G ⟨0,by decide⟩)=(151982897591039338164256009637084480:ℤ) :=
  (product_box (gval ⟨0,by decide⟩) (gval ⟨0,by decide⟩)).trans norm_checked_0
theorem cross_checked_0 : Medium.total 11 (fun i => Medium.total 9 (fun j => (weighted i j:ℤ)*((gval ⟨0,by decide⟩) i j)*(hval i j))) = (3424623998903967281888811967096560:ℤ) := by decide +kernel
theorem cross_0 : ipair 10 8 A (G ⟨0,by decide⟩) H=(3424623998903967281888811967096560:ℤ) :=
  (product_box (gval ⟨0,by decide⟩) hval).trans cross_checked_0
theorem trace_0 : (B:ℤ)*ipair 10 8 A (G ⟨0,by decide⟩) (G ⟨0,by decide⟩)≤(tr ⟨0,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨0,by decide⟩) := by
  rw [norm_0]
  decide +kernel
theorem err_0 : 8*(ipair 10 8 A (G ⟨0,by decide⟩) H-(M:ℤ)*β ⟨0,by decide⟩*P ⟨0,by decide⟩)^2≤(err ⟨0,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨0,by decide⟩) := by
  rw [cross_0]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_10_8
