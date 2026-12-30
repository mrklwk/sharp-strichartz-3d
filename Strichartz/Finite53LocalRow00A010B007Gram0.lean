module

public import Strichartz.Finite53LocalRow00A010B007Setup
import all Strichartz.Finite53LocalRow00A010B007Setup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Local53.Row0_10_7
open Finset Free.Stability.Hermite Strichartz.Bareiss.Finite31 Strichartz.Bareiss.Finite46
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44 Strichartz.Med.Local50
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
theorem gram_0_0 : G ⟨0,by decide⟩ ⟨0,by decide⟩=
    (if (0:ℕ)=0 then ((B*S^2*C ⟨0,by decide⟩:ℕ):ℤ) else 0)-
    Medium.total 11 (fun i => Medium.total 8 (fun j =>
      weighted i j*residuals.get (0*88+i*8+j)*residuals.get (0*88+i*8+j))) := by decide +kernel
theorem gramrow_0 : ∀ l : E,G ⟨0,by decide⟩ l=
    (if ⟨0,by decide⟩=l then ((B*S^2*C ⟨0,by decide⟩:ℕ):ℤ) else 0)-
    ∑ i : Y,(Resolvent32.p 10 7 i*cost i:ℕ)*H ⟨0,by decide⟩ i*H l i := by
  intro l
  have he : (∑ i : Y,(Resolvent32.p 10 7 i*cost i:ℕ)*H ⟨0,by decide⟩ i*H l i)=
      Medium.total 11 (fun i => Medium.total 8 (fun j =>
        weighted i j*residuals.get (0*88+i*8+j)*residuals.get (l.val*88+i*8+j))) := by
    simp_rw [←weight_checked]
    simpa only [H] using (sum_box 10 7 (fun i j =>
      weighted i j*residuals.get (0*88+i*8+j)*residuals.get (l.val*88+i*8+j)))
  rw [he]
  fin_cases l
  · exact gram_0_0

end Strichartz.Med.Local53.Row0_10_7
