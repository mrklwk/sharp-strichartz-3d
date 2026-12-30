module

public import Strichartz.TinyOrbit
import all Strichartz.TinyOrbit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The four orientations are summed exactly once, also when an
unordered pair consists of two identical indices. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

variable (a b : ℕ)

def fold (M : Index → Index → ℚ) (i k : Index) :=
  ∑ x ∈ orbit a b i, ∑ z ∈ orbit a b k, M x z

abbrev Representatives := ↥(reps a b)

def kernel (M : Index → Index → ℚ) : RatTest.Mat (Representatives a b) :=
  fun i k => fold a b M i.val k.val

def pivots : List (Representatives a b) :=
  ((List.range (a+1)).flatMap (fun i => (List.range (b+1)).map (fun j => (i,j)))).filterMap
    (fun i => if h : i ∈ reps a b then some ⟨i,h⟩ else none)

noncomputable section

theorem square_valid (f : Index → ℂ) (hf : supported f) (i : Index)
    (hi : square (u f) a b i ≠ 0) : valid i ∧ valid (other a b i) := by
  have h (k : Index) (hk : u f k ≠ 0) : valid k := by
    by_contra he
    have hz := hf k (fun h => he (.inl h)) (lt_of_not_ge (fun h => he (.inr h)))
    exact hk (by simp [u,hz])
  exact ⟨h i (left_ne_zero_of_mul hi),h _ (right_ne_zero_of_mul hi)⟩

theorem square_eq (v : Index → ℂ) {i x : Index} (hi : i ∈ reps a b) (hx : x ∈ orbit a b i) :
    square v a b x = square v a b i := by
  have hm := (mem_filter.mp (mem_filter.mp hi).1).1
  simp only [orbit,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · rfl
  · rw [square,square,reflect a b hm,mul_comm]

theorem product_sum (F : Index → Index → ℝ)
    (h : ∀ i k, F i k ≠ 0 → (valid i ∧ valid (other a b i)) ∧
      (valid k ∧ valid (other a b k))) :
    (∑ i ∈ box a b, ∑ k ∈ box a b, F i k) =
      ∑ i ∈ reps a b, ∑ k ∈ reps a b, ∑ x ∈ orbit a b i, ∑ z ∈ orbit a b k, F x z := by
  rw [restricted a b (fun i => ∑ k ∈ box a b, F i k) (by
    intro i _ hi
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hi
    exact (h i k hk).1)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=reps a b) (t:=orbit a b i)]
  refine sum_congr rfl fun x _ => ?_
  exact restricted a b (F x) (fun k _ hk => (h x k hk).2)

theorem form_nn (M : Index → Index → ℚ) (hm : RatTest.Positive (kernel a b M))
    (f : Index → ℂ) (hf : supported f) : 0 ≤ form a b (square (u f) a b) M := by
  let v := square (u f) a b
  let F := fun i k => (conj (v i) * v k).re * (M i k:ℝ)
  have hp := hm.nn (fun i => v i.val)
  let W := fun i k : Index => (conj (v i) * v k).re * (fold a b M i k:ℝ)
  change 0 ≤ ∑ i : Representatives a b, ∑ k : Representatives a b, W i.val k.val at hp
  simp_rw [sum_coe_sort (reps a b) (W _)] at hp
  rw [sum_coe_sort (reps a b) (fun i => ∑ k ∈ reps a b, W i k)] at hp
  change 0 ≤ ∑ i ∈ box a b, ∑ k ∈ box a b, F i k
  rw [product_sum a b F (by
    intro i k h
    exact ⟨square_valid a b f hf _ (show v i ≠ 0 from fun hi => h (by simp [F,hi])),
      square_valid a b f hf _ (show v k ≠ 0 from fun hk => h (by simp [F,hk]))⟩)]
  refine hp.trans_eq ?_
  refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
  simp only [W,fold,Rat.cast_sum,mul_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun z hz => ?_
  simp only [F,v,square_eq a b (u f) hi hx,square_eq a b (u f) hk hz]

end
end Strichartz.Free.Stability.Hermite.Squares
