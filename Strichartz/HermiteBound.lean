module

public import Strichartz.HermiteFinite
import all Strichartz.HermiteFinite

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Passing from the finite tests to a bound on an infinite tensor square.
The high-degree tail of the diagonal correction enters the quartic test
only through the scalar residual mass s. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset

theorem Row.matrix (r : Row) (hr : r.check=true) (hq : r.Quartic) (hm : r.Middle)
    (f : Index → ℂ) (hf : supported f) {s Z V D : ℝ} (hs : HasSum (y f) s)
    (hz : HasSum (fun i => r.z i * y f i) Z) (hv : HasSum (r.pair f) V)
    (hd : HasSum (comp f) D) : 2*‖f (0,0)‖^2 * Z - V ≤ D := by
  have hg : HasSum (ground f) (‖f (0,0)‖^2) := hasSum_ite_eq (0,0) _
  have he : HasSum (r.excess f)
      (‖f (0,0)‖^2 * Z + Z * ‖f (0,0)‖^2 - V + r.corr f s - D) :=
    (by_total ((((times hg hz).add (times hz hg)).sub hv).add (r.correction f s hs))).sub hd
  have h₁ := hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional Index) (s:=small)
    (f:=fun t => if t ∈ small then r.excess f t else 0)
    (fun t ht => if_neg ht)
  rw [sum_congr rfl (g:=r.excess f) (fun t ht => if_pos ht)] at h₁
  have h₂ := hasSum_le (fun t => show r.excess f t ≤ _ from by
    split
    · exact le_rfl
    · exact r.excess_nonpos hr hm f hf t ‹_›) he h₁
  have h₃ := hq f hf s ((hs.summable.sum_le_tsum (box 14 14) (fun i _ => y_nn f i)).trans_eq
    hs.tsum_eq)
  linarith only [h₂,h₃]

end Strichartz.Free.Stability.Hermite
