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
theorem residual_14 : ∀ i : Y,G ⟨14,by decide⟩ i=(M:ℤ)*χ ⟨14,by decide⟩ i-
    integerOp 28 28 (field ⟨14,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_14 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨14,by decide⟩) i j)*((gval ⟨14,by decide⟩) i j))) = (360128987727883062254281254987212371710663114368600201478280:ℤ) := by decide +kernel
theorem norm_14 : ipair 28 28 A (G ⟨14,by decide⟩) (G ⟨14,by decide⟩)=(360128987727883062254281254987212371710663114368600201478280:ℤ) :=
  (product_box (gval ⟨14,by decide⟩) (gval ⟨14,by decide⟩)).trans norm_checked_14
theorem cross_checked_14 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨14,by decide⟩) i j)*(hval i j))) = (0:ℤ) := by decide +kernel
theorem cross_14 : ipair 28 28 A (G ⟨14,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨14,by decide⟩) hval).trans cross_checked_14
theorem trace_14 : (B:ℤ)*ipair 28 28 A (G ⟨14,by decide⟩) (G ⟨14,by decide⟩)≤(tr ⟨14,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨14,by decide⟩) := by
  rw [norm_14]
  decide +kernel
theorem err_14 : 8*(ipair 28 28 A (G ⟨14,by decide⟩) H-(M:ℤ)*β ⟨14,by decide⟩*P ⟨14,by decide⟩)^2≤(err ⟨14,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨14,by decide⟩) := by
  rw [cross_14]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
