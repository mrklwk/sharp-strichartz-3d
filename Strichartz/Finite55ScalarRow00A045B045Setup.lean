module

public import Strichartz.Finite55ScalarRow00A045B045Data
import all Strichartz.Finite55ScalarRow00A045B045Data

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
theorem hM : 0<M := by decide +kernel
theorem hB : 0<B := by decide +kernel
theorem ha : ∀ i,0<A i := by decide +kernel
theorem hd : ∀ i : Y,B*Resolvent32.p 45 45 i≤A i*di i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel
theorem hb : ∀ e,0<β e := by decide +kernel
theorem hb₀ : 0<β₀ := by decide +kernel
theorem hq : ∀ e,q e*β e≤B*m e := by decide +kernel
theorem hq₀ : q₀*β₀≤B*m₀ := by decide +kernel
theorem hmass₀ : m₀=∑ i : Y,Resolvent32.p 45 45 i*χ₀ i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel
theorem hmass : ∀ e,m e=∑ i : Y,Resolvent32.p 45 45 i*χ e i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel
theorem grouped₀ : ∀ i,χ₀ i≠0 → rep₀=i ∨ rep₀=reflection 45 45 i := by decide +kernel
theorem grouped : ∀ e i,χ e i≠0 → rep e=i ∨ rep e=reflection 45 45 i := by decide +kernel
theorem features₀ : ∀ i r,χ₀ i≠0 → f 45 45 i r=f 45 45 rep₀ r := by
  intro i r hi
  rcases grouped₀ i hi with h | h
  · rw [h]
  · rw [h,feature_reflection]
theorem features : ∀ e i r,χ e i≠0 → f 45 45 i r=f 45 45 (rep e) r := by
  intro e i r hi
  rcases grouped e i hi with h | h
  · rw [h]
  · rw [h,feature_reflection]
theorem split : ∀ i : Y,di i+full i.1 i.2=mass+q₀*χ₀ i+∑ e,q e*χ e i := by decide +kernel
theorem weights_positive : tests 45 45 (Finite30.fastCost (row 0) 45 45)=true := by decide +kernel
theorem trace : 8*(∑ e,tr e)≤7*B := by decide +kernel

end Strichartz.Med.Scalar55.Row0_45_45
