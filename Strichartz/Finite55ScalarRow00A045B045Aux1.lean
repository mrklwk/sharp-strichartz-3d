module

public import Strichartz.Finite55ScalarRow00A045B045Setup
import all Strichartz.Finite55ScalarRow00A045B045Setup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Scalar55.Row0_45_45
open Finset Free.Stability.Hermite Strichartz.Bareiss.Finite31 Strichartz.Bareiss.Finite46
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44
open Strichartz.Med.Local55
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
theorem residual_1 : ∀ i : Y,G ⟨1,by decide⟩ i=(M:ℤ)*χ ⟨1,by decide⟩ i-
    integerOp 45 45 (field ⟨1,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_1 : Medium.total 46 (fun i => Medium.total 46 (fun j => (weighted i j:ℤ)*((gval ⟨1,by decide⟩) i j)*((gval ⟨1,by decide⟩) i j))) = (69981011760481513876620528858629544924445217335942628244420112017524464093576320:ℤ) := by decide +kernel
theorem norm_1 : ipair 45 45 A (G ⟨1,by decide⟩) (G ⟨1,by decide⟩)=(69981011760481513876620528858629544924445217335942628244420112017524464093576320:ℤ) :=
  (product_box (gval ⟨1,by decide⟩) (gval ⟨1,by decide⟩)).trans norm_checked_1
theorem cross_checked_1 : Medium.total 46 (fun i => Medium.total 46 (fun j => (weighted i j:ℤ)*((gval ⟨1,by decide⟩) i j)*(hval i j))) = (2329127281806715660389626718439051648266743073032043227381346754560:ℤ) := by decide +kernel
theorem cross_1 : ipair 45 45 A (G ⟨1,by decide⟩) H=(2329127281806715660389626718439051648266743073032043227381346754560:ℤ) :=
  (product_box (gval ⟨1,by decide⟩) hval).trans cross_checked_1
theorem trace_1 : (B:ℤ)*ipair 45 45 A (G ⟨1,by decide⟩) (G ⟨1,by decide⟩)≤(tr ⟨1,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨1,by decide⟩) := by
  rw [norm_1]
  decide +kernel
theorem err_1 : 8*(ipair 45 45 A (G ⟨1,by decide⟩) H-(M:ℤ)*β ⟨1,by decide⟩*P ⟨1,by decide⟩)^2≤(err ⟨1,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨1,by decide⟩) := by
  rw [cross_1]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_45_45
