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
theorem residual_2 : ∀ i : Y,G ⟨2,by decide⟩ i=(M:ℤ)*χ ⟨2,by decide⟩ i-
    integerOp 45 45 (field ⟨2,by decide⟩) i.1 i.2 := by decide +kernel
theorem norm_checked_2 : Medium.total 46 (fun i => Medium.total 46 (fun j => (weighted i j:ℤ)*((gval ⟨2,by decide⟩) i j)*((gval ⟨2,by decide⟩) i j))) = (99886082005247480959697428977941733616126456067395118207280827299935803812045440:ℤ) := by decide +kernel
theorem norm_2 : ipair 45 45 A (G ⟨2,by decide⟩) (G ⟨2,by decide⟩)=(99886082005247480959697428977941733616126456067395118207280827299935803812045440:ℤ) :=
  (product_box (gval ⟨2,by decide⟩) (gval ⟨2,by decide⟩)).trans norm_checked_2
theorem cross_checked_2 : Medium.total 46 (fun i => Medium.total 46 (fun j => (weighted i j:ℤ)*((gval ⟨2,by decide⟩) i j)*(hval i j))) = (2769026955694301557190860440556818283418045393522328656411426615040:ℤ) := by decide +kernel
theorem cross_2 : ipair 45 45 A (G ⟨2,by decide⟩) H=(2769026955694301557190860440556818283418045393522328656411426615040:ℤ) :=
  (product_box (gval ⟨2,by decide⟩) hval).trans cross_checked_2
theorem trace_2 : (B:ℤ)*ipair 45 45 A (G ⟨2,by decide⟩) (G ⟨2,by decide⟩)≤(tr ⟨2,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨2,by decide⟩) := by
  rw [norm_2]
  decide +kernel
theorem err_2 : 8*(ipair 45 45 A (G ⟨2,by decide⟩) H-(M:ℤ)*β ⟨2,by decide⟩*P ⟨2,by decide⟩)^2≤(err ⟨2,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨2,by decide⟩) := by
  rw [cross_2]
  decide +kernel

end Strichartz.Med.Scalar55.Row0_45_45
