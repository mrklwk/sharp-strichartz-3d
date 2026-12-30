module

public import Strichartz.FourBlockBessel
import all Strichartz.FourBlockBessel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Projection defect in total degree at least five, for data whose two
planes have neither degree one nor degree two. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset

theorem partial_mass (a b : ℕ) (hn : 5 ≤ a+b) (F G : Index → ℂ)
    (hz : ∀ i ∈ forbidden a b, F i = 0) :
    ‖F (0,0)-G (0,0)‖^2 + ‖F (a,b)-G (a,b)‖^2 +
    (∑ i ∈ forbidden a b, ‖G i‖^2) ≤ ∑ i ∈ box a b, ‖F i-G i‖^2 := by
  have he : (∑ i ∈ forbidden a b, ‖G i‖^2) =
      ∑ i ∈ forbidden a b, ‖F i-G i‖^2 :=
    sum_congr rfl fun i hi => by simp [hz i hi]
  have hh : insert (0,0) (insert (a,b) (forbidden a b)) ⊆ box a b := by
    refine insert_subset (by simp [box]) (insert_subset (by simp [box]) (filter_subset _ _))
  have h0 : (0,0) ∉ insert (a,b) (forbidden a b) := by
    simp only [mem_insert,Prod.mk.injEq,forbidden,mem_filter]
    omega
  have h1 : (a,b) ∉ forbidden a b := by
    simp only [forbidden,mem_filter]
    omega
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hh fun i _ _ => sq_nonneg _)
  rw [sum_insert h0,sum_insert h1,he,add_assoc]

def defect (n : ℕ) (F G : ℕ → Index → ℂ) :=
  ∑ b ∈ range (n+1), ∑ i ∈ box (n-b) b, ‖F b i-G b i‖^2

theorem compare (n : ℕ) (hn : 5 ≤ n) (F G : ℕ → Index → ℂ)
    (hz : ∀ b ∈ range (n+1),∀ i ∈ forbidden (n-b) b, F b i = 0)
    (hg : endpoints n G ≤ 3/2*badMass n G) :
    2/5*endpoints n F ≤ defect n F G := by
  have htot := sum_le_sum (s := range (n+1)) fun b hb =>
    partial_mass (n-b) b (by omega) (F b) (G b) (hz b hb)
  rw [sum_add_distrib,sum_add_distrib] at htot
  have hx := split_pure n hn (fun b => F b (0,0)) (fun b => G b (0,0))
  have hy := split_pure n hn (fun b => F b (n-b,b)) (fun b => G b (n-b,b))
  unfold endpoints badMass at hg
  unfold defect endpoints
  linarith only [htot,hx,hy,hg]

theorem projection_defect (n : ℕ) (hn : 5 ≤ n) (F : ℕ → Index → ℂ)
    (hz : ∀ b ∈ range (n+1),∀ i ∈ forbidden (n-b) b, F b i = 0) :
    2/5*endpoints n F ≤ defect n F (fun b => removed (n-b,b) (F b)) :=
  compare n hn F _ hz (high_removed n hn F)

end Strichartz.Free.Stability.Hermite.Four
