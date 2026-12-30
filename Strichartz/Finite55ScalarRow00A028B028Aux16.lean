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
theorem residual_16 : ∀ i : Y,G ⟨16,by decide⟩ i=(M:ℤ)*χ ⟨16,by decide⟩ i-
    integerOp 28 28 (field ⟨16,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_16 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨16,by decide⟩) i j)*((gval ⟨16,by decide⟩) i j))) = (461006991123986383810037678958210474301529149701817586893056:ℤ) := by decide +kernel
theorem norm_16 : ipair 28 28 A (G ⟨16,by decide⟩) (G ⟨16,by decide⟩)=(461006991123986383810037678958210474301529149701817586893056:ℤ) :=
  (product_box (gval ⟨16,by decide⟩) (gval ⟨16,by decide⟩)).trans norm_checked_16
theorem cross_checked_16 : Medium.total 29 (fun i => Medium.total 29 (fun j => (weighted i j:ℤ)*((gval ⟨16,by decide⟩) i j)*(hval i j))) = (2016526410917615130798083063292165355525733563595968:ℤ) := by decide +kernel
theorem cross_16 : ipair 28 28 A (G ⟨16,by decide⟩) H=(2016526410917615130798083063292165355525733563595968:ℤ) :=
  (product_box (gval ⟨16,by decide⟩) hval).trans cross_checked_16
theorem trace_16 : (B:ℤ)*ipair 28 28 A (G ⟨16,by decide⟩) (G ⟨16,by decide⟩)≤(tr ⟨16,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨16,by decide⟩) := by
  rw [norm_16]
  decide +kernel
theorem err_16 : 8*(ipair 28 28 A (G ⟨16,by decide⟩) H-(M:ℤ)*β ⟨16,by decide⟩*P ⟨16,by decide⟩)^2≤(err ⟨16,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨16,by decide⟩) := by
  rw [cross_16]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_28_28
