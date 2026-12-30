module

public import Strichartz.MedBareiss
import all Strichartz.MedBareiss

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A local exact trace certificate for the existing fraction-free evaluator.
Only consecutive integer matrices are checked, so the kernel need not expand
an entire nested elimination before it can verify one entry. -/
namespace Strichartz.Bareiss.FiniteNext
open Free.Gauss.RatTest
variable {X : Type} [Fintype X]

def Step (M N : ZMat X) (p : X) (d : ℤ) : Prop :=
  0 < M p p ∧ d ≠ 0 ∧ ∀ i j, d * N i j = M p p * M i j - M i p * M j p

instance (M N : ZMat X) (p : X) (d : ℤ) : Decidable (Step M N p d) := by
  unfold Step
  infer_instance

omit [Fintype X] in
theorem change_of_step {M N : ZMat X} {p : X} {d : ℤ} (h : Step M N p d) :
    change M p d = N := by
  funext i j
  unfold change
  exact Int.ediv_eq_of_eq_mul_right h.2.1 (h.2.2 i j).symm

theorem run_cons_of_step {M N : ZMat X} {p : X} {d : ℤ} {ps : List X}
    (h : Step M N p d) (hn : run N (M p p) ps = true) :
    run M d (p::ps) = true := by
  rw [run,if_pos h.1,change_of_step h]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h.2.2),hn⟩

theorem run_nil_of_zero {M : ZMat X} {d : ℤ} (h : ∀ i j, M i j = 0) :
    run M d [] = true := decide_eq_true h

theorem checkQ_of_trace {K : Mat X} {ps : List X} {c : ℕ} {M : ZMat X}
    (hcommon : common K = c) (hclear : clear K c = M)
    (hbase : 0 < (c:ℤ) ∧ ∀ i j, lift M 1 c i j = K i j)
    (htrace : run M 1 ps = true) : checkQ ps K = true := by
  simp only [checkQ,hcommon,hclear]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hbase,htrace⟩

end Strichartz.Bareiss.FiniteNext
