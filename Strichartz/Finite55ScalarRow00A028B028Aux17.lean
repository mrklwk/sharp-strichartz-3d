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
theorem residual_17 : ∀ i : Y,G ⟨17,by decide⟩ i=(M:ℤ)*χ ⟨17,by decide⟩ i-
    integerOp 28 28 (field ⟨17,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_17 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨17,by decide⟩) i j)*((gval ⟨17,by decide⟩) i j))) = (643054234238248444236229032376412765759546334063839186144112:ℤ) := by decide +kernel
theorem norm_17 : ipair 28 28 A (G ⟨17,by decide⟩) (G ⟨17,by decide⟩)=(643054234238248444236229032376412765759546334063839186144112:ℤ) :=
  (product_box (gval ⟨17,by decide⟩) (gval ⟨17,by decide⟩)).trans norm_checked_17
theorem cross_checked_17 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨17,by decide⟩) i j)*(hval i j))) = (0:ℤ) := by decide +kernel
theorem cross_17 : ipair 28 28 A (G ⟨17,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨17,by decide⟩) hval).trans cross_checked_17
theorem trace_17 : (B:ℤ)*ipair 28 28 A (G ⟨17,by decide⟩) (G ⟨17,by decide⟩)≤(tr ⟨17,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨17,by decide⟩) := by
  rw [norm_17]
  decide +kernel
theorem err_17 : 8*(ipair 28 28 A (G ⟨17,by decide⟩) H-(M:ℤ)*β ⟨17,by decide⟩*P ⟨17,by decide⟩)^2≤(err ⟨17,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨17,by decide⟩) := by
  rw [cross_17]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
