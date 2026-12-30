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
theorem residual_7 : ∀ i : Y,G ⟨7,by decide⟩ i=(M:ℤ)*χ ⟨7,by decide⟩ i-
    integerOp 28 28 (field ⟨7,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_7 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨7,by decide⟩) i j)*((gval ⟨7,by decide⟩) i j))) = (19432595607532192470983217562680633912055362587634902488992:ℤ) := by decide +kernel
theorem norm_7 : ipair 28 28 A (G ⟨7,by decide⟩) (G ⟨7,by decide⟩)=(19432595607532192470983217562680633912055362587634902488992:ℤ) :=
  (product_box (gval ⟨7,by decide⟩) (gval ⟨7,by decide⟩)).trans norm_checked_7
theorem cross_checked_7 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨7,by decide⟩) i j)*(hval i j))) = (453998931485254128043376788339568311527487577532768:ℤ) := by decide +kernel
theorem cross_7 : ipair 28 28 A (G ⟨7,by decide⟩) H=(453998931485254128043376788339568311527487577532768:ℤ) :=
  (product_box (gval ⟨7,by decide⟩) hval).trans cross_checked_7
theorem trace_7 : (B:ℤ)*ipair 28 28 A (G ⟨7,by decide⟩) (G ⟨7,by decide⟩)≤(tr ⟨7,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨7,by decide⟩) := by
  rw [norm_7]
  decide +kernel
theorem err_7 : 8*(ipair 28 28 A (G ⟨7,by decide⟩) H-(M:ℤ)*β ⟨7,by decide⟩*P ⟨7,by decide⟩)^2≤(err ⟨7,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨7,by decide⟩) := by
  rw [cross_7]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
