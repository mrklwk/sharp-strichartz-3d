module

public import Strichartz.TripleSumEdges
import all Strichartz.TripleSumEdges
public import Strichartz.TripleSymm
import all Strichartz.TripleSymm
public import Strichartz.TripleApex
import all Strichartz.TripleApex

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! All homogeneous degrees of the three-coordinate polynomial estimate. -/
open Finset
namespace Strichartz.TripleBlock

theorem poly_q_nonneg (n : ℕ) (z : Col n → ℂ) :
    0 ≤ ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      let c := n-a-b
      (q a b c : ℝ) * ↑(a.factorial * b.factorial * c.factorial) *
        ‖entry (poly n z) a b c‖^2 := by
  by_cases hn : 19 ≤ n
  · have hm (a b c : ℕ) (_ : a+b+c = n) : 0 ≤ mass (poly n z) a b c := by
      unfold mass
      positivity
    simpa only [mass,mul_assoc] using high_sum n hn (mass (poly n z)) hm
      (swap₁ n z) (swap₂ n z) (apex n hn z)
  · exact low_all n (lt_of_not_ge hn) z

theorem poly_gap (n : ℕ) (z : Col n → ℂ)
    (h : ℕ → ℕ → ℕ → ℂ)
    (hh : ∀ a b c, a+b+c = n → forbidden a b c → h a b c = 0) :
    (∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      let c := n-a-b
      (d a b c : ℝ) * ↑(a.factorial * b.factorial * c.factorial) * ‖h a b c‖^2) ≤
    ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      let c := n-a-b
      ↑(a.factorial * b.factorial * c.factorial) * ‖h a b c - entry (poly n z) a b c‖^2 :=
  gap n (entry (poly n z)) (poly_q_nonneg n z) h hh

end Strichartz.TripleBlock
