module

public import Strichartz.TinyFold
import all Strichartz.TinyFold
public import Strichartz.TinyPositive
import all Strichartz.TinyPositive

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # From rational positivity tests to the planar quartic inequality -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

namespace Data
variable (g : Data) (r : Row)

def matrix (a b : ℕ) : RatTest.Mat (Representatives a b) :=
  kernel a b (fun i k => diag r a b i k - P a b i k - g.C a b i k)

def test (a b : ℕ) : Bool :=
  Bareiss.checkQ (pivots a b) (g.matrix r a b)

def check : Bool :=
  g.boundary r && decide (∀ t ∈ Row.small, g.test r t.1 t.2 = true)

theorem single (a b : ℕ) (h : g.test r a b = true) (f : Index → ℂ) (hf : supported f) :
    r.excess f (a,b) + form a b (square (u f) a b) (g.C a b) ≤ 0 := by
  have hp := Bareiss.positiveQ h
  have he := form_nn a b (fun i k => diag r a b i k - P a b i k - g.C a b i k) hp f hf
  rw [form_sub,form_sub] at he
  rw [excess]
  linarith only [he]

theorem all (hg : g.check r = true) (f : Index → ℂ) (hf : supported f) (s : ℝ) :
    (∑ t ∈ Row.small, r.excess f t) ≤ r.corr f s := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hg
  have hp := g.positive r hg.1 f hf s
  have ht := sum_nonpos (s:=Row.small) (fun t ht => g.single r t.1 t.2 (hg.2 t ht) f hf)
  rw [sum_add_distrib] at ht
  linarith only [ht,hp]

theorem tiny (hg : g.check r = true) : r.Tiny := by
  intro v t _
  exact g.all r hg _ (lift_supported _ _ v) _

end Data
end Strichartz.Free.Stability.Hermite.Squares
