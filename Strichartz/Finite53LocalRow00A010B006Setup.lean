module

public import Strichartz.Finite53LocalRow00A010B006Data
import all Strichartz.Finite53LocalRow00A010B006Data

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Local53.Row0_10_6
open Finset Free.Stability.Hermite Strichartz.Bareiss.Finite31 Strichartz.Bareiss.Finite46
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44 Strichartz.Med.Local50
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
theorem hd : ∀ i,0<di i := by decide +kernel
theorem hS : 0<S := by decide +kernel
theorem hB : 0<B := by decide +kernel
theorem split : ∀ i : Y,di i+full i.1 i.2=mass+extra i := by decide +kernel
theorem group_checked : ∀ e,C e=∑ i : Y,if group i=e then Resolvent32.p 10 6 i*extra i else 0 := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel
theorem grouped : ∀ i : Y,extra i≠0 → rep (group i)=i ∨ rep (group i)=reflection 10 6 i := by
  decide +kernel
theorem features : ∀ i r,extra i≠0 → f 10 6 i r=f 10 6 (rep (group i)) r :=
  grouped_features 10 6 extra group rep grouped
theorem rounding : ∀ i : Y,B≤di i*cost i := by decide +kernel
theorem weight_checked : ∀ i : Y,weighted i.1 i.2=(Resolvent32.p 10 6 i*cost i:ℕ) := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel
theorem weights_positive : tests 10 6 (Finite30.fastCost (row 0) 10 6)=true := by decide +kernel

end Strichartz.Med.Local53.Row0_10_6
