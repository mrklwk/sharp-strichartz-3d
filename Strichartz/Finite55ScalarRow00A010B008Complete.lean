module

public import Strichartz.Finite55ScalarRow00A010B008Head
import all Strichartz.Finite55ScalarRow00A010B008Head
public import Strichartz.Finite55ScalarRow00A010B008Aux0
import all Strichartz.Finite55ScalarRow00A010B008Aux0
public import Lean.Util.CollectAxioms
import all Lean.Util.CollectAxioms

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Scalar55.Row0_10_8
open Finset Free.Stability.Hermite Strichartz.Bareiss.Finite31 Strichartz.Bareiss.Finite46
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44
open Strichartz.Med.Local55
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
theorem residual : ∀ e i,G e i=(M:ℤ)*χ e i-integerOp 10 8 (field e) i.1 i.2 := by
  intro e
  fin_cases e
  · exact residual_0
theorem traces : ∀ e,(B:ℤ)*ipair 10 8 A (G e) (G e)≤(tr e:ℤ)*((M:ℤ)^2*β e) := by
  intro e
  fin_cases e
  · exact trace_0
theorem errors : ∀ e,8*(ipair 10 8 A (G e) H-(M:ℤ)*β e*P e)^2≤(err e:ℤ)*((M:ℤ)^2*β e) := by
  intro e
  fin_cases e
  · exact err_0
theorem rect : (row 0).Rect 10 8 := by
  apply rect_of_contra (row 0) (Free.Stability.Hermite.checked 0 (by decide)) 10 8 weights_positive
  exact Strichartz.Med.Local55.integer_certificate 10 8 mass M B full di A χ₀ H χ G
    rep₀ rep field₀ field β₀ m₀ q₀ β m q tr err P
    hM hB ha hd hb hb₀ hq hq₀ hmass₀ hmass features₀ features split main_residual residual
    traces errors trace cost
#print axioms rect
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let root := `Strichartz.Med.Scalar55.Row0_10_8.rect
  unless (env.find? root).isSome do throwError "Missing scalar block"
  for ax in (← Lean.collectAxioms root) do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "Unexpected axiom in scalar block: {ax}"
  logInfo m!"Original planar row 0 block (10,8), using 3 scalar products: standard axioms only."

end Strichartz.Med.Scalar55.Row0_10_8
