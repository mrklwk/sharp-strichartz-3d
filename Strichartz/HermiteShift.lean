module

public import Strichartz.HermiteEndpoints
import all Strichartz.HermiteEndpoints

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Shift the vector by a multiple of the symmetric endpoint vector
before applying the unweighted contraction. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset
open scoped Classical

def edge (a b : ℕ) (i : Index) := if endRow a b i then (1:ℝ) else 0

def column (a b : ℕ) := applyZ a b (adj a b (edge a b))

variable (a b : ℕ)

theorem adj_edge (hn : (a,b) ≠ (0,0)) (r : ℕ) :
    adj a b (edge a b) r = 2 * Z a b (0,0) r := by
  have he (i : Index) : edge a b i =
      (if i=(0,0) then 1 else 0) + (if i=(a,b) then 1 else 0) := by
    unfold edge endRow
    split_ifs <;> grind
  have h₀ : (0,0) ∈ box a b := by simp [box]
  have h₁ : (a,b) ∈ box a b := by simp [box]
  simp only [adj,he,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq',
    if_pos h₀,if_pos h₁,Z_edges,two_mul]

theorem col_edge (hn : (a,b) ≠ (0,0)) (i : Index) (hi : endRow a b i) :
    column a b i = p (a+b) b := by
  rcases hi with rfl|rfl <;>
    simp only [column,applyZ,adj_edge a b hn,Z_edges,mul_left_comm _ (2:ℝ),
      ← sq,← mul_sum,edges a b _ (.inl rfl)] <;> ring

theorem shifted (v : Index → ℝ) (t : ℝ) :
    (∑ r ∈ cols a b, adj a b v r ^ 2) ≤
      ∑ i ∈ box a b, ((v i - t * edge a b i)^2 +
        2*t*(v i * column a b i) - t^2*(edge a b i * column a b i)) := by
  let u := adj a b (edge a b)
  let w := fun i => v i - t * edge a b i
  have hw : ∑ r ∈ cols a b, adj a b w r ^ 2 ≤ ∑ i ∈ box a b, w i ^ 2 := by
    have h := weighted a b (c:=0) (q:=0) (by norm_num) le_rfl (by simp)
      (fun _ => 1) w (fun i _ => .inr (by simp [cost]))
    simpa using h
  have h' (r : ℕ) : adj a b w r = adj a b v r - t * u r := by
    simp only [w,u,adj,mul_sub,mul_left_comm _ t,sum_sub_distrib,← mul_sum]
  have he (r : ℕ) : adj a b v r ^ 2 = adj a b w r ^ 2 +
      2*t*(adj a b v r * u r) - t^2*(u r * u r) := by rw [h']; ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,column,pairing]
  exact sub_le_sub (add_le_add hw le_rfl) le_rfl

end Strichartz.Free.Stability.Hermite
