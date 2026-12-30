module

public import Strichartz.Finite55ScalarRow00A028B028Head
import all Strichartz.Finite55ScalarRow00A028B028Head
public import Strichartz.Finite55ScalarRow00A028B028Aux0
import all Strichartz.Finite55ScalarRow00A028B028Aux0
public import Strichartz.Finite55ScalarRow00A028B028Aux1
import all Strichartz.Finite55ScalarRow00A028B028Aux1
public import Strichartz.Finite55ScalarRow00A028B028Aux2
import all Strichartz.Finite55ScalarRow00A028B028Aux2
public import Strichartz.Finite55ScalarRow00A028B028Aux3
import all Strichartz.Finite55ScalarRow00A028B028Aux3
public import Strichartz.Finite55ScalarRow00A028B028Aux4
import all Strichartz.Finite55ScalarRow00A028B028Aux4
public import Strichartz.Finite55ScalarRow00A028B028Aux5
import all Strichartz.Finite55ScalarRow00A028B028Aux5
public import Strichartz.Finite55ScalarRow00A028B028Aux6
import all Strichartz.Finite55ScalarRow00A028B028Aux6
public import Strichartz.Finite55ScalarRow00A028B028Aux7
import all Strichartz.Finite55ScalarRow00A028B028Aux7
public import Strichartz.Finite55ScalarRow00A028B028Aux8
import all Strichartz.Finite55ScalarRow00A028B028Aux8
public import Strichartz.Finite55ScalarRow00A028B028Aux9
import all Strichartz.Finite55ScalarRow00A028B028Aux9
public import Strichartz.Finite55ScalarRow00A028B028Aux10
import all Strichartz.Finite55ScalarRow00A028B028Aux10
public import Strichartz.Finite55ScalarRow00A028B028Aux11
import all Strichartz.Finite55ScalarRow00A028B028Aux11
public import Strichartz.Finite55ScalarRow00A028B028Aux12
import all Strichartz.Finite55ScalarRow00A028B028Aux12
public import Strichartz.Finite55ScalarRow00A028B028Aux13
import all Strichartz.Finite55ScalarRow00A028B028Aux13
public import Strichartz.Finite55ScalarRow00A028B028Aux14
import all Strichartz.Finite55ScalarRow00A028B028Aux14
public import Strichartz.Finite55ScalarRow00A028B028Aux15
import all Strichartz.Finite55ScalarRow00A028B028Aux15
public import Strichartz.Finite55ScalarRow00A028B028Aux16
import all Strichartz.Finite55ScalarRow00A028B028Aux16
public import Strichartz.Finite55ScalarRow00A028B028Aux17
import all Strichartz.Finite55ScalarRow00A028B028Aux17
public import Strichartz.Finite55ScalarRow00A028B028Aux18
import all Strichartz.Finite55ScalarRow00A028B028Aux18
public import Strichartz.Finite55ScalarRow00A028B028Aux19
import all Strichartz.Finite55ScalarRow00A028B028Aux19
public import Strichartz.Finite55ScalarRow00A028B028Aux20
import all Strichartz.Finite55ScalarRow00A028B028Aux20
public import Strichartz.Finite55ScalarRow00A028B028Aux21
import all Strichartz.Finite55ScalarRow00A028B028Aux21
public import Strichartz.Finite55ScalarRow00A028B028Aux22
import all Strichartz.Finite55ScalarRow00A028B028Aux22
public import Lean.Util.CollectAxioms
import all Lean.Util.CollectAxioms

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
theorem residual : ∀ e i,G e i=(M:ℤ)*χ e i-integerOp 28 28 (field e) i.1 i.2 := by
  intro e
  fin_cases e
  · exact residual_0
  · exact residual_1
  · exact residual_2
  · exact residual_3
  · exact residual_4
  · exact residual_5
  · exact residual_6
  · exact residual_7
  · exact residual_8
  · exact residual_9
  · exact residual_10
  · exact residual_11
  · exact residual_12
  · exact residual_13
  · exact residual_14
  · exact residual_15
  · exact residual_16
  · exact residual_17
  · exact residual_18
  · exact residual_19
  · exact residual_20
  · exact residual_21
  · exact residual_22
theorem traces : ∀ e,(B:ℤ)*ipair 28 28 A (G e) (G e)≤(tr e:ℤ)*((M:ℤ)^2*β e) := by
  intro e
  fin_cases e
  · exact trace_0
  · exact trace_1
  · exact trace_2
  · exact trace_3
  · exact trace_4
  · exact trace_5
  · exact trace_6
  · exact trace_7
  · exact trace_8
  · exact trace_9
  · exact trace_10
  · exact trace_11
  · exact trace_12
  · exact trace_13
  · exact trace_14
  · exact trace_15
  · exact trace_16
  · exact trace_17
  · exact trace_18
  · exact trace_19
  · exact trace_20
  · exact trace_21
  · exact trace_22
theorem errors : ∀ e,8*(ipair 28 28 A (G e) H-(M:ℤ)*β e*P e)^2≤(err e:ℤ)*((M:ℤ)^2*β e) := by
  intro e
  fin_cases e
  · exact err_0
  · exact err_1
  · exact err_2
  · exact err_3
  · exact err_4
  · exact err_5
  · exact err_6
  · exact err_7
  · exact err_8
  · exact err_9
  · exact err_10
  · exact err_11
  · exact err_12
  · exact err_13
  · exact err_14
  · exact err_15
  · exact err_16
  · exact err_17
  · exact err_18
  · exact err_19
  · exact err_20
  · exact err_21
  · exact err_22
theorem rect : (row 0).Rect 28 28 := by
  apply rect_of_contra (row 0) (Free.Stability.Hermite.checked 0 (by decide)) 28 28 weights_positive
  exact Strichartz.Med.Local55.integer_certificate 28 28 mass M B full di A χ₀ H χ G
    rep₀ rep field₀ field β₀ m₀ q₀ β m q tr err P
    hM hB ha hd hb hb₀ hq hq₀ hmass₀ hmass features₀ features split main_residual residual
    traces errors trace cost
#print axioms rect
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let root := `Strichartz.Med.Scalar55.Row0_28_28.rect
  unless (env.find? root).isSome do throwError "Missing scalar block"
  for ax in (← Lean.collectAxioms root) do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "Unexpected axiom in scalar block: {ax}"
  logInfo m!"Original planar row 0 block (28,28), using 47 scalar products: standard axioms only."

end Strichartz.Med.Scalar55.Row0_28_28
