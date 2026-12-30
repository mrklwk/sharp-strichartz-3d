module

public import Strichartz.Finite30Trace
import all Strichartz.Finite30Trace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A complete local elimination trace checked without nested elimination. -/
namespace Strichartz.Bareiss.Finite30
open Free.Gauss.RatTest
variable {X : Type} [Fintype X]

def trace : List (ZMat X) → ℤ → List X → Bool
  | [M], _, [] => decide (∀ i j, M i j = 0)
  | M :: N :: ms, d, p :: ps =>
      decide (FiniteNext.Step M N p d) && trace (N :: ms) (M p p) ps
  | _, _, _ => false

theorem run_of_trace {M : ZMat X} {ms : List (ZMat X)} {d : ℤ} {ps : List X}
    (h : trace (M :: ms) d ps = true) : run M d ps = true := by
  induction ps generalizing M ms d with
  | nil =>
    cases ms with
    | nil => exact FiniteNext.run_nil_of_zero (of_decide_eq_true h)
    | cons N ms => simp [trace] at h
  | cons p ps ih =>
    cases ms with
    | nil => simp [trace] at h
    | cons N ms =>
      have he := Bool.and_eq_true_iff.mp h
      exact FiniteNext.run_cons_of_step (of_decide_eq_true he.1) (ih he.2)

end Strichartz.Bareiss.Finite30
