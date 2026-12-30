module

public import Strichartz.FourBlockPure
import all Strichartz.FourBlockPure
public import Strichartz.FourBlockExchange
import all Strichartz.FourBlockExchange
public import Strichartz.BasisCollisionDefs
import all Strichartz.BasisCollisionDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! High total degrees of the four-coordinate projection.

Each bidegree (n-b,b) is in circular coordinates. The opposite
endpoints give the two planes. Within each plane first and second
are the Cartesian pure-power coordinates up to phases. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset

def endpoints (n : ℕ) (F : ℕ → Index → ℂ) :=
  pureMass n (fun b => F b (0,0)) + pureMass n (fun b => F b (n-b,b))

def badMass (n : ℕ) (F : ℕ → Index → ℂ) :=
  ∑ b ∈ range (n+1), ∑ i ∈ forbidden (n-b) b, ‖F b i‖^2

theorem high (n : ℕ) (hn : 5 ≤ n) (u : ℕ → ℕ → ℂ) :
    endpoints n (fun b => synthesis (n-b) b (u b)) ≤
      3/2 * badMass n (fun b => synthesis (n-b) b (u b)) := by
  have hh : (fun b => synthesis (n-b) b (u b) (n-b,b)) = head n u := by
    funext b
    simpa only [other,Nat.sub_zero,head] using
      (exchange (n-b) b (u b) (i := (0,0)) (by simp [box]))
  have hb : badMass n (fun b => synthesis (n-b) b (u b)) =
      2*(∑ b ∈ range (n+1),(energy (n-b) b 1 (u b) + energy (n-b) b 2 (u b))) := by
    rw [badMass,mul_sum]
    refine sum_congr rfl fun b _ => disjoint_sum _ _ (by omega) _
  rw [hb,endpoints,hh]
  change pureMass n (head n u) + pureMass n (head n u) ≤ _
  linarith only [plane_bound n hn u]

/-- The high-degree mass comparison on the actual projected coefficients. -/
theorem high_removed (n : ℕ) (hn : 5 ≤ n) (v : ℕ → Index → ℂ) :
    endpoints n (fun b => removed (n-b,b) (v b)) ≤
      3/2 * badMass n (fun b => removed (n-b,b) (v b)) :=
  high n hn (fun b r => ∑ j ∈ box (n-b) b,(Z (n-b) b j r:ℂ)*v b j)

end Strichartz.Free.Stability.Hermite.Four
