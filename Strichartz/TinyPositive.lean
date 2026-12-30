module

public import Strichartz.TinyCross
import all Strichartz.TinyCross
public import Strichartz.TinyReindex
import all Strichartz.TinyReindex
public import Strichartz.TinyExcess
import all Strichartz.TinyExcess

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The total of the corrections on a tensor square, including the
linear and constant terms in the mass, is nonnegative. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

namespace Data
variable (g : Data)

def C (a b : ℕ) (i k : Index) : ℚ :=
  g.H (some (i,k)) (some (other a b k,other a b i))

noncomputable section
def E (B : Finset Pair) (v : Pair → ℂ) :=
  ∑ p ∈ B, ∑ q ∈ B, (conj (v p) * v q).re * (g.H (some p) (some q) : ℝ)

def L (B : Finset Pair) (v : Pair → ℂ) :=
  ∑ p ∈ B, (v p).re * (g.H (some p) none : ℝ)

theorem E_nn (B : Finset Pair) (v : Pair → ℂ) (s : ℝ) :
    0 ≤ g.E B v + ((g.H none none:ℝ)*s + 2*g.L B v)*s := by
  let w : Tag → ℂ := fun p => Option.elim p (s : ℂ) v
  have hp := g.gram.nn (insertNone B) w
  change 0 ≤ ∑ p ∈ insertNone B, ∑ q ∈ insertNone B,
    (conj (w p) * w q).re * (g.H p q:ℝ) at hp
  have h₁ (p : Pair) : (conj (w none)*w (some p)).re * (g.H none (some p):ℝ) =
      (v p).re * (g.H (some p) none:ℝ) * s := by
    rw [g.symm]; simp [w]; ring
  have h₂ (p : Pair) : (conj (w (some p))*w none).re * (g.H (some p) none:ℝ) =
      (v p).re * (g.H (some p) none:ℝ) * s := by simp [w]; ring
  have h₀ : (conj (w none) * w none).re = s*s := by simp [w]
  simp only [sum_insertNone,sum_add_distrib,h₀,h₁,h₂,←sum_mul] at hp
  change 0 ≤ s*s*(g.H none none:ℝ) + g.L B v*s + (g.L B v*s + g.E B v) at hp
  linarith only [hp]

theorem E_form (v : Index → ℂ) :
    g.E pairs (mixed v) = ∑ t ∈ Row.small, form t.1 t.2 (square v t.1 t.2) (g.C t.1 t.2) := by
  unfold E
  rw [regroup _ (fun p q h => g.balanced_of_ne p q (fun he => by
    apply h
    rw [he,Rat.cast_zero,mul_zero]))]
  refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  unfold C
  congr 2
  simp only [mixed,square,map_mul,starRingEnd_self_apply]
  ring

theorem positive (r : Row) (hg : g.boundary r = true) (f : Index → ℂ) (hf : supported f)
    (s : ℝ) : 0 ≤
    (∑ t ∈ Row.small, form t.1 t.2 (square (u f) t.1 t.2) (g.C t.1 t.2)) + r.corr f s := by
  have hp := g.E_nn pairs (mixed (u f)) s
  rw [g.E_form,g.constant r hg,L,g.linear r hg f hf] at hp
  exact hp

end
end Data
end Strichartz.Free.Stability.Hermite.Squares
