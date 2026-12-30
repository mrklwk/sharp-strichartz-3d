module

public import Strichartz.Finite53LocalRow00A012B004Residual0
import all Strichartz.Finite53LocalRow00A012B004Residual0
public import Strichartz.Finite53LocalRow00A012B004Gram0
import all Strichartz.Finite53LocalRow00A012B004Gram0
public import Lean.Util.CollectAxioms
import all Lean.Util.CollectAxioms

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Local53.Row0_12_4
open Finset Free.Stability.Hermite Strichartz.Bareiss.Finite31 Strichartz.Bareiss.Finite46
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44 Strichartz.Med.Local50
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
theorem residual_checked : ∀ e i,H e i=(S:ℤ)*(if group i=e then (extra i:ℤ) else 0)-
    integerOp 12 4 (field e) i.1 i.2 := by
  intro e
  fin_cases e
  · exact residual_0
theorem gram_checked : ∀ e k,G e k=(if e=k then ((B*S^2*C e:ℕ):ℤ) else 0)-
    ∑ i : Y,(Resolvent32.p 12 4 i*cost i:ℕ)*H e i*H k i := by
  intro e
  fin_cases e
  · exact gramrow_0
theorem nonnegative (x : E → ℝ) :
    0 ≤ Strichartz.Resolvent32.form (fun e k => (G e k:ℝ)) x x := by
  exact Strichartz.Local50.integer_weighted_dominance G (fun _ => 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) x
theorem rect : (row 0).Rect 12 4 := by
  apply rect_of_contra (row 0) (Free.Stability.Hermite.checked 0 (by decide)) 12 4 weights_positive
  exact integer_certificate_of_form 12 4 mass S B full di extra cost group rep C field H G
    hd hS hB split group_checked features residual_checked rounding gram_checked nonnegative
#print axioms rect
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let root := `Strichartz.Med.Local53.Row0_12_4.rect
  unless (env.find? root).isSome do throwError "Missing complete local block"
  for ax in (← Lean.collectAxioms root) do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "Unexpected axiom in local block: {ax}"
  logInfo m!"Complete local block (12,4): standard axioms only."

end Strichartz.Med.Local53.Row0_12_4
