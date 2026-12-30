module

public import Strichartz.TinyScale
import all Strichartz.TinyScale

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The extra mass coordinate

For a pair of equal nonzero indices the correction vector is measured
relative to the vector for the high-degree tail. This leaves only one
linear column and one scalar to identify with the given row. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

namespace Data
variable (g : Data) (r : Row)

def boundary : Bool :=
  decide (g.H none none = (r.diag:ℚ)/10^21 ∧
    ∀ i ∈ box 7 7, 2 ≤ max i.1 i.2 → i.1+i.2 ≤ 7 →
      g.H (some (i,i)) none = (r.hq i - (r.diag:ℚ)/10^21) * fac i)

noncomputable section

theorem constant (hg : g.boundary r = true) : (g.H none none:ℝ) = r.h₀ := by
  have h := (of_decide_eq_true hg).1
  rw [h,Row.h₀]
  push_cast
  rfl

theorem boundary_diag (hg : g.boundary r = true) (i : Index) (hi : 2 ≤ max i.1 i.2) :
    (g.H (some (i,i)) none:ℝ) = (r.h i - r.h₀) * fac i := by
  by_cases hu : i.1+i.2 ≤ 7
  · have hm : i ∈ box 7 7 := by simp [box]; omega
    rw [(of_decide_eq_true hg).2 i hm hi hu]
    simp only [Row.hq,Row.h,Row.h₀]
    push_cast
    rfl
  have h : ¬active (i,i) := by simp only [active]; omega
  rw [g.zero h]
  simp only [Row.h,Row.read,Row.h₀,if_neg (show ¬i.1+i.2 < 8 by omega)]
  split <;> simp

theorem diff_none {i k : Index} (hi : i ∈ base) (hk : k ∈ base) :
    diff (some (i,k)) = diff none ↔ i=k := by
  simp only [base,box,mem_product,mem_range] at hi hk
  change (delta i.1 k.1,delta i.2 k.2) = (delta 0 0,delta 0 0) ↔ _
  rw [Prod.mk.injEq,delta_iff (by omega) (by omega) (by omega) (by omega),
    delta_iff (by omega) (by omega) (by omega) (by omega)]
  simp [Prod.ext_iff]

def mixed (v : Index → ℂ) (p : Pair) := v p.1 * conj (v p.2)

theorem align (hg : g.boundary r = true) (f : Index → ℂ) (hf : supported f)
    {i k : Index} (hi : i ∈ base) (hk : k ∈ base) :
    (mixed (u f) (i,k)).re * (g.H (some (i,k)) none : ℝ) =
      if k=i then (r.h i-r.h₀)*y f i else 0 := by
  by_cases hk' : k=i
  · subst k
    rw [if_pos rfl]
    by_cases ha : 2 ≤ max i.1 i.2
    · have hn : i ≠ (0,0) := by intro h; subst i; simp at ha
      simp only [mixed,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
        g.boundary_diag r hg i ha,y,if_neg hn]
      rw [←norm_u f i]
      ring
    have hn : ¬active (i,i) := by
      rintro ⟨_,h,_,hne⟩
      exact hne (congrArg (fun j : Index => (j,j)) (h.resolve_right ha))
    simp [g.zero hn,off_support hf ha]
  · simp only [H,if_neg (mt (diff_none hi hk).mp (Ne.symm hk')),if_neg hk',
      Rat.cast_zero,mul_zero]

theorem linear (hg : g.boundary r = true) (f : Index → ℂ) (hf : supported f) :
    (∑ p ∈ pairs, (mixed (u f) p).re * (g.H (some p) none : ℝ)) = r.adjustment f := by
  rw [pairs,sum_product]
  apply sum_congr rfl
  intro i hi
  rw [sum_congr rfl (fun k hk => g.align r hg f hf hi hk),sum_ite_eq',if_pos hi]

end
end Data
end Strichartz.Free.Stability.Hermite.Squares
