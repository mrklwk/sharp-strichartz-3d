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
theorem residual_20 : ∀ i : Y,G ⟨20,by decide⟩ i=(M:ℤ)*χ ⟨20,by decide⟩ i-
    integerOp 28 28 (field ⟨20,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_20 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨20,by decide⟩) i j)*((gval ⟨20,by decide⟩) i j))) = (851270619368217153661511073590508497261497701030295508824368:ℤ) := by decide +kernel
theorem norm_20 : ipair 28 28 A (G ⟨20,by decide⟩) (G ⟨20,by decide⟩)=(851270619368217153661511073590508497261497701030295508824368:ℤ) :=
  (product_box (gval ⟨20,by decide⟩) (gval ⟨20,by decide⟩)).trans norm_checked_20
theorem cross_checked_20 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨20,by decide⟩) i j)*(hval i j))) = (0:ℤ) := by decide +kernel
theorem cross_20 : ipair 28 28 A (G ⟨20,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨20,by decide⟩) hval).trans cross_checked_20
theorem trace_20 : (B:ℤ)*ipair 28 28 A (G ⟨20,by decide⟩) (G ⟨20,by decide⟩)≤(tr ⟨20,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨20,by decide⟩) := by
  rw [norm_20]
  decide +kernel
theorem err_20 : 8*(ipair 28 28 A (G ⟨20,by decide⟩) H-(M:ℤ)*β ⟨20,by decide⟩*P ⟨20,by decide⟩)^2≤(err ⟨20,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨20,by decide⟩) := by
  rw [cross_20]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
