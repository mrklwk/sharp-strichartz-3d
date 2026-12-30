module

public import Strichartz.HermiteWeights
import all Strichartz.HermiteWeights

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The infinite family of large Hermite matrix inequalities, uniformly
in all eleven rows. No support or symmetry hypothesis is needed here. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset
open scoped Classical

def other (a b : ℕ) (i : Index) : Index := (a-i.1,b-i.2)

def Row.diagWeight (r : Row) (a b : ℕ) (i : Index) :=
  if endRow a b i then 1-r.z (a,b) else 1+r.interior i (other a b i)

theorem Row.tail (r : Row) (hr : r.check=true) (a b : ℕ) (hn : 1944 ≤ a+b)
    (v : Index → ℂ) :
    projected a b v ≤ ∑ i ∈ box a b, r.diagWeight a b i * ‖v i‖^2 := by
  have hc := r.bound_nn hr
  apply weighted_complex a b hc (q:=(r.bound:ℝ)/27) (by positivity)
    ((mul_le_mul_of_nonneg_left (p_small hn) hc).trans_eq (by ring))
  intro i hi
  right
  by_cases he : endRow a b i
  · rw [diagWeight,if_pos he]
    have h := r.end_bound hr (a,b) (by dsimp; omega)
    have hw : 0 ≤ 1-r.z (a,b) :=
      nonneg_of_mul_nonneg_right ((show 0 ≤ 1+(r.bound:ℝ)/27 by positivity).trans h)
        (by positivity)
    exact h.trans (mul_le_mul_of_nonneg_right (cost_edge a b hc he) hw)
  rw [diagWeight,if_neg he]
  simp only [box,mem_product,mem_range] at hi
  have h := r.interior_bound hr i (other a b i) (by simp only [other]; omega)
  exact (add_le_add_right h 1).trans (le_mul_of_one_le_left
    (by linarith [show 0 ≤ (r.bound:ℝ)/27 by positivity]) (cost_pos a b hc i))

theorem table_tail (j : ℕ) (hj : j < 11) (a b : ℕ) (hn : 1944 ≤ a+b)
    (v : Index → ℂ) :
    projected a b v ≤ ∑ i ∈ box a b, (row j).diagWeight a b i * ‖v i‖^2 :=
  (row j).tail (checked j hj) a b hn v

end Strichartz.Free.Stability.Hermite
