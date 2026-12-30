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
theorem residual_21 : ∀ i : Y,G ⟨21,by decide⟩ i=(M:ℤ)*χ ⟨21,by decide⟩ i-
    integerOp 28 28 (field ⟨21,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_21 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨21,by decide⟩) i j)*((gval ⟨21,by decide⟩) i j))) = (851270619368217153661510214708607326874798012972517862041360:ℤ) := by decide +kernel
theorem norm_21 : ipair 28 28 A (G ⟨21,by decide⟩) (G ⟨21,by decide⟩)=(851270619368217153661510214708607326874798012972517862041360:ℤ) :=
  (product_box (gval ⟨21,by decide⟩) (gval ⟨21,by decide⟩)).trans norm_checked_21
theorem cross_checked_21 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨21,by decide⟩) i j)*(hval i j))) = (0:ℤ) := by decide +kernel
theorem cross_21 : ipair 28 28 A (G ⟨21,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨21,by decide⟩) hval).trans cross_checked_21
theorem trace_21 : (B:ℤ)*ipair 28 28 A (G ⟨21,by decide⟩) (G ⟨21,by decide⟩)≤(tr ⟨21,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨21,by decide⟩) := by
  rw [norm_21]
  decide +kernel
theorem err_21 : 8*(ipair 28 28 A (G ⟨21,by decide⟩) H-(M:ℤ)*β ⟨21,by decide⟩*P ⟨21,by decide⟩)^2≤(err ⟨21,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨21,by decide⟩) := by
  rw [cross_21]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
