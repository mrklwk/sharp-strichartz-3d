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
theorem residual_5 : ∀ i : Y,G ⟨5,by decide⟩ i=(M:ℤ)*χ ⟨5,by decide⟩ i-
    integerOp 28 28 (field ⟨5,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_5 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨5,by decide⟩) i j)*((gval ⟨5,by decide⟩) i j))) = (9856549527867134960222065759753532847272616340757994728248:ℤ) := by decide +kernel
theorem norm_5 : ipair 28 28 A (G ⟨5,by decide⟩) (G ⟨5,by decide⟩)=(9856549527867134960222065759753532847272616340757994728248:ℤ) :=
  (product_box (gval ⟨5,by decide⟩) (gval ⟨5,by decide⟩)).trans norm_checked_5
theorem cross_checked_5 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨5,by decide⟩) i j)*(hval i j))) = (0:ℤ) := by decide +kernel
theorem cross_5 : ipair 28 28 A (G ⟨5,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨5,by decide⟩) hval).trans cross_checked_5
theorem trace_5 : (B:ℤ)*ipair 28 28 A (G ⟨5,by decide⟩) (G ⟨5,by decide⟩)≤(tr ⟨5,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨5,by decide⟩) := by
  rw [norm_5]
  decide +kernel
theorem err_5 : 8*(ipair 28 28 A (G ⟨5,by decide⟩) H-(M:ℤ)*β ⟨5,by decide⟩*P ⟨5,by decide⟩)^2≤(err ⟨5,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨5,by decide⟩) := by
  rw [cross_5]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
