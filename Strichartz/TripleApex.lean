module

public import Strichartz.TripleEdge
import all Strichartz.TripleEdge
public import Strichartz.TripleBlockGap
import all Strichartz.TripleBlockGap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Multiplying the six-term inequality by n! recovers exactly the
forbidden masses at one endpoint of the degree n triangle. -/
namespace Strichartz.TripleBlock
noncomputable section
open Finset

theorem poly_relations (n : ℕ) (hn : 19 ≤ n) (z : Col n → ℂ) :
    relations n (fun i j => entry (poly n z) (n-(i+j)) i j) := by
  have h (i j : ℕ) (hh : i+j ≤ 4) :
      entry (poly n z) (n-(i+j)) i j = ∑ k, z k*edge n k i j :=
    poly_entry n _ i j (by omega) z
  have he (k : Col n) := edge_relations (k:=k) hn (by have hk := k.isLt; unfold Col at k; omega)
  simp only [relations,h 0 0 (by decide),h 1 0 (by decide),h 2 0 (by decide),
    h 1 1 (by decide),h 3 0 (by decide),h 2 1 (by decide),h 2 2 (by decide),h 3 1 (by decide),
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine ⟨?_,?_,?_⟩ <;> refine sum_congr rfl fun k _ => ?_
  · linear_combination (z k) * (he k).1
  · linear_combination (z k) * (he k).2.1
  · linear_combination (z k) * (he k).2.2

set_option maxHeartbeats 2000000 in
theorem apex (n : ℕ) (hn : 19 ≤ n) (z : Col n → ℂ) :
    2/3 * mass (poly n z) n 0 0 ≤ 2*mass (poly n z) (n-1) 1 0 +
    (2*mass (poly n z) (n-2) 2 0 + mass (poly n z) (n-2) 1 1) +
    2*mass (poly n z) (n-3) 2 1 +
    (2*mass (poly n z) (n-4) 3 1 + mass (poly n z) (n-4) 2 2) := by
  obtain ⟨ha,hb,hc⟩ := poly_relations n hn z
  norm_num at ha hb hc
  have hN : (19:ℝ) ≤ n := by exact_mod_cast hn
  have he := @TripleHigh.bound (n:ℝ)
  push_cast at he
  have ht := he hN ha hb hc
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₁ : (0:ℝ) < n-1 := by linarith [(show (19:ℝ) ≤ n by exact_mod_cast hn)]
  have h₂ : (0:ℝ) < n-2 := by linarith [(show (19:ℝ) ≤ n by exact_mod_cast hn)]
  have h₃ : (0:ℝ) < n-3 := by linarith [(show (19:ℝ) ≤ n by exact_mod_cast hn)]
  have f (i : ℕ) (hi : i < 4) :
      ((n-i).factorial:ℝ) = ((n:ℝ)-i)*((n-(i+1)).factorial:ℝ) := by
    have he := Nat.factorial_succ (n-(i+1))
    rw [show n-(i+1)+1 = n-i by omega] at he
    rw [he,Nat.cast_mul,Nat.cast_sub (by omega : i ≤ n)]
  have f₀ := f 0 (by decide)
  have f₁ := f 1 (by decide)
  have f₂ := f 2 (by decide)
  have f₃ := f 3 (by decide)
  norm_num at f₀ f₁ f₂ f₃
  norm_num [Nat.factorial,mass,f₀,f₁,f₂,f₃]
  have hs := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (n:ℝ)*(n-1:ℝ)*(n-2:ℝ)*(n-3:ℝ)*((n-4).factorial:ℝ) by positivity)
  unfold TripleHigh.energy at hs
  field_simp at hs
  linarith only [mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ (n-4).factorial by positivity)]

end
end Strichartz.TripleBlock
