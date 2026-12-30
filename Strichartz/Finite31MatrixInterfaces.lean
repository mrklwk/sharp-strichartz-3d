module

public import Strichartz.Finite30TraceBatch
import all Strichartz.Finite30TraceBatch

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Positivity certificates may be used directly, without reconstructing the
normalization chosen by a particular Boolean matrix evaluator. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Squares
open Gauss

theorem Good.of_positive31 {j a b : ℕ}
    (hp : RatTest.Positive ((data j).matrix (row j) a b)) : Good j a b := by
  intro f hf
  have he := form_nn a b
    (fun i k => diag (row j) a b i k - P a b i k - (data j).C a b i k) hp f hf
  rw [form_sub,form_sub] at he
  rw [excess]
  linarith only [he]

theorem Good.of_scaled_trace31 {j a b : ℕ}
    (M : Bareiss.ZMat (Representatives a b)) (c : ℤ)
    (ps : List (Representatives a b)) (hc : 0 < c)
    (he : (data j).matrix (row j) a b = Bareiss.lift M 1 c)
    (hr : Bareiss.run M 1 ps = true) : Good j a b := by
  apply Good.of_positive31
  rw [he]
  exact Bareiss.sound hr (by norm_num) hc

#print axioms Good.of_scaled_trace31
end Strichartz.Free.Stability.Hermite.Squares
