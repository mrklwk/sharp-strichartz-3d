module

public import Strichartz.MedDual
import all Strichartz.MedDual

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The square roots cancel upon rescaling the columns of the dual
quadratic form. The order of the resulting matrix is min(a,b)+1. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Medium
open Finset Real Gauss.Zonal

abbrev Col (a b : ℕ) := Fin (min a b+1)

theorem gram_nonneg {X : Type} [Fintype X] {A : X → X → ℝ}
    (h : Gram A) (u : X → ℝ) : 0 ≤ ∑ i, ∑ j, (u i * u j) * A i j := by
  have he := h.nn univ (fun i => (u i:ℂ))
  simpa [bracket] using he

theorem reduce_gram {X I : Type} [Fintype X] [DecidableEq X] (S : Finset I)
    (d : X → ℝ) (c : I → ℝ) (P : I → X → ℝ)
    (h : Gram (fun i j => (if i=j then d i else 0) -
      ∑ k ∈ S, c k * P k i * P k j))
    (u : X → ℝ) :
    ∑ k ∈ S, c k * (∑ i, P k i * u i)^2 ≤ ∑ i, d i * u i ^ 2 := by
  have hh := gram_nonneg h u
  simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,
    sub_nonneg,mul_sum] at hh
  simp only [sq,sum_mul_sum]
  simp only [mul_sum]
  refine le_trans ?_ (hh.trans_eq (sum_congr rfl fun i _ => mul_comm _ _))
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

variable (a b : ℕ)

def kernel (s : ℝ) (c : Index → ℝ) (r t : Col a b) :=
  (if r=t then s*D a b r ^ 2 else 0) -
    ∑ i ∈ box a b, (c i * B a b i ^ 2) * P a b i r * P a b i t

theorem contra_gram {s : ℝ} {c : Index → ℝ} (h : Gram (kernel a b s c)) :
    Contra a b s c := by
  intro u
  let v (r : ℕ) := u r / D a b r
  have he := reduce_gram (box a b) (fun r : Col a b => s * D a b r ^ 2)
    (fun i => c i * B a b i ^ 2) (fun i (r : Col a b) => P a b i r)
    h (fun r => v r)
  have hl (i : Index) :
      c i * applyZ a b u i ^ 2 =
      c i * B a b i ^ 2 * (∑ r : Col a b, P a b i r * v r)^2 := by
    rw [(formulas a b u).1,mul_pow,← mul_assoc,cols,
      Fin.sum_univ_eq_sum_range (fun r => P a b i r * v r)]
  simp only [hl]
  refine he.trans_eq ?_
  rw [(formulas a b u).2,cols,mul_sum,
    Fin.sum_univ_eq_sum_range (fun r => s * D a b r ^ 2 * v r ^ 2)]
  exact sum_congr rfl (fun _ _ => mul_assoc _ _ _)

end Strichartz.Free.Stability.Hermite.Medium
