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
theorem residual_13 : ∀ i : Y,G ⟨13,by decide⟩ i=(M:ℤ)*χ ⟨13,by decide⟩ i-
    integerOp 28 28 (field ⟨13,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_13 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨13,by decide⟩) i j)*((gval ⟨13,by decide⟩) i j))) = (219330765768410124576090718382917772664678181083099102690384:ℤ) := by decide +kernel
theorem norm_13 : ipair 28 28 A (G ⟨13,by decide⟩) (G ⟨13,by decide⟩)=(219330765768410124576090718382917772664678181083099102690384:ℤ) :=
  (product_box (gval ⟨13,by decide⟩) (gval ⟨13,by decide⟩)).trans norm_checked_13
theorem cross_checked_13 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨13,by decide⟩) i j)*(hval i j))) = (1420027947927103305208089594306707473733400371961344:ℤ) := by decide +kernel
theorem cross_13 : ipair 28 28 A (G ⟨13,by decide⟩) H=(1420027947927103305208089594306707473733400371961344:ℤ) :=
  (product_box (gval ⟨13,by decide⟩) hval).trans cross_checked_13
theorem trace_13 : (B:ℤ)*ipair 28 28 A (G ⟨13,by decide⟩) (G ⟨13,by decide⟩)≤(tr ⟨13,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨13,by decide⟩) := by
  rw [norm_13]
  decide +kernel
theorem err_13 : 8*(ipair 28 28 A (G ⟨13,by decide⟩) H-(M:ℤ)*β ⟨13,by decide⟩*P ⟨13,by decide⟩)^2≤(err ⟨13,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨13,by decide⟩) := by
  rw [cross_13]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
