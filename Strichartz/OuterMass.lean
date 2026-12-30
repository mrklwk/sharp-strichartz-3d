module

public import Strichartz.OuterChecks
import all Strichartz.OuterChecks
public import Strichartz.BasisColumnOdd
import all Strichartz.BasisColumnOdd

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Group the rectangular sum by degree. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Outer
open Finset

def mass (n b k : ℕ) := (n.choose k:ℝ) * K n k b ^ 2

theorem mass_nn (n b k : ℕ) : 0 ≤ mass n b k := by unfold mass; positivity

theorem mass_total (n b : ℕ) : ∑ k ∈ range (n+1), mass n b k =
    2^n*(n.choose b:ℝ) := by
  simpa only [mass,sq,← mul_assoc,if_true] using K_orth n b b


theorem mass_sym (n b k : ℕ) (hk : k ≤ n) :
    mass n b (n-k) = mass n b k := by
  have h : ((-1:ℝ)^b)^2 = 1 := by rw [← pow_mul,Nat.mul_comm b 2,pow_mul]; norm_num
  rw [mass,mass,Nat.choose_symm hk,K_rev hk,mul_pow,h,one_mul]

variable {r : Row} {u : Plan} (hr : r.check = true) (hh : verify r u = true)

def charge (u : Plan) (r : Row) (a b : ℕ) (i : Index) : ℕ :=
  if i.1+i.2 < r.cutoff then u.v (i.1+i.2) (min i.1 i.2)
  else if (a-i.1)+(b-i.2) < r.cutoff then u.v ((a-i.1)+(b-i.2)) (min (a-i.1) (b-i.2))
  else u.base

include hr hh in
theorem price_bound (a b : ℕ) (hn : 2*r.cutoff ≤ a+b)
    (i : Index) (hi : i ∈ box a b) (h : interiorRow a b i) :
    1000 ≤ charge u r a b i * r.interior i (other a b i) := by
  simp only [box,mem_product,mem_range] at hi
  unfold charge
  split
  · rename_i hi'
    exact local_cost hh hr _ _ h.2.1 hi' (by simp only [other]; omega)
  split
  · rename_i hi' hj'
    have he : r.interior i (other a b i) = r.interior (other a b i) i := by
      unfold Row.interior
      rw [add_comm (r.x i)]
      ring
    rw [he]
    exact local_cost hh hr (other a b i) i h.2.2 hj' (by omega)
  exact global_cost hh hr _ _ (by omega) (by simp only [other]; omega)

include hr hh in
theorem bound_cell (a b : ℕ) (hn : 2*r.cutoff ≤ a+b)
    (i : Index) (hi : i ∈ box a b) :
    (1000*4^(a+b))*r.reciprocal a b i ≤
      4*((a.choose i.1:ℝ)*b.choose i.2*charge u r a b i)*K (a+b) (i.1+i.2) b ^ 2 := by
  unfold Row.reciprocal
  split
  · rename_i h
    have hp := price_bound hr hh a b hn i hi h
    have hd : 0 < r.interior i (other a b i) :=
      pos_of_mul_pos_right ((show (0:ℝ) < 1000 by norm_num).trans_le hp) (by positivity)
    rw [← mul_div_assoc,div_le_iff₀ hd]
    unfold entrySq
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤
      (a.choose i.1:ℝ)*b.choose i.2*K (a+b) (i.1+i.2) b ^ 2 by positivity)]
  simp only [mul_zero]
  positivity

theorem price_large (hh : verify r u = true) {k : ℕ} (hk : r.cutoff ≤ k) : u.price k = u.base := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hh
  simp [Plan.price,List.getElem?_eq_none (hh.1.2.1.trans hk)]

def slice (a b k : ℕ) := (box a b).filter fun i => i.1+i.2=k

theorem slice_mem {a b k : ℕ} {i : Index} : i ∈ slice a b k ↔
    i.1 ≤ a ∧ i.2 ≤ b ∧ i.1+i.2=k := by simp [slice,box,and_assoc]

theorem low_sum (a b k : ℕ) (v : ℕ → ℕ) :
    ∑ i ∈ slice a b k, a.choose i.1*b.choose i.2*v (min i.1 i.2) ≤ mix a b k v := by
  unfold mix
  refine sum_le_sum_of_subset ?_
  intro i hi
  exact mem_antidiagonal.mpr (slice_mem.mp hi).2.2

theorem reverse_sum (a b k : ℕ) (hk : k ≤ a+b) (v : ℕ → ℕ) :
    ∑ i ∈ slice a b k, a.choose i.1*b.choose i.2*v (min (a-i.1) (b-i.2)) =
    ∑ i ∈ slice a b (a+b-k), a.choose i.1*b.choose i.2*v (min i.1 i.2) := by
  apply sum_bij' (fun i _ => other a b i) (fun i _ => other a b i)
  all_goals intro i hi; rw [slice_mem] at hi
  · simp only [slice_mem,other]; omega
  · simp only [slice_mem,other]; omega
  · simp only [other,Prod.ext_iff]; omega
  · simp only [other,Prod.ext_iff]; omega
  · simp only [other,Nat.choose_symm hi.1,Nat.choose_symm hi.2.1]


include hh in
theorem slice_sum (a b k : ℕ) (hn : 2*r.cutoff ≤ a+b) (hk : k ≤ a+b) :
    ∑ i ∈ slice a b k, a.choose i.1*b.choose i.2*charge u r a b i ≤
      (a+b).choose k*u.price (min k (a+b-k)) := by
  by_cases h : k < r.cutoff
  · rw [min_eq_left (by omega)]
    refine le_trans (le_of_eq ?_) ((low_sum a b k (u.v k)).trans (coefficients hh k h a b hn))
    exact sum_congr rfl fun i hi => by rw [charge,(slice_mem.mp hi).2.2,if_pos h]
  have hc (i : Index) (hi : i ∈ slice a b k) :
      charge u r a b i = if a+b-k < r.cutoff then u.v (a+b-k) (min (a-i.1) (b-i.2))
      else u.base := by
    obtain ⟨h₁,h₂,h₃⟩ := slice_mem.mp hi
    rw [charge,h₃,if_neg h,show a-i.1+(b-i.2)=a+b-k by omega]
  by_cases h' : a+b-k < r.cutoff
  · rw [min_eq_right (by omega),← Nat.choose_symm hk]
    refine le_trans (le_of_eq ?_) ((low_sum a b _ (u.v (a+b-k))).trans
      (coefficients hh _ h' a b hn))
    rw [← reverse_sum a b k hk]
    exact sum_congr rfl fun i hi => by rw [hc i hi,if_pos h']
  rw [price_large hh (by omega),Nat.add_choose_eq, sum_mul]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset (s := slice a b k)
    (fun _ hi => mem_antidiagonal.mpr (slice_mem.mp hi).2.2))
  exact sum_congr rfl fun i hi => by rw [hc i hi,if_neg h']

def total (u : Plan) (n b : ℕ) :=
  ∑ k ∈ range (n+1), mass n b k * u.price (min k (n-k))

include hr hh in
theorem grouped (a b : ℕ) (hn : 2*r.cutoff ≤ a+b) :
    (1000*4^(a+b))*(∑ i ∈ box a b, r.reciprocal a b i) ≤
      4*total u (a+b) b := by
  rw [mul_sum]
  refine (sum_le_sum (fun i hi => bound_cell hr hh a b hn i hi)).trans ?_
  have hm : ∀ i ∈ box a b, i.1+i.2 ∈ range (a+b+1) := by
    simp only [box,mem_product,mem_range]
    intros;omega
  rw [← sum_fiberwise_of_maps_to (g := fun i : Index => i.1+i.2) hm,total,mul_sum]
  refine sum_le_sum ?_
  intro k hk
  have hk' := mem_range_succ_iff.mp hk
  have he : ((∑ i ∈ slice a b k, a.choose i.1*b.choose i.2*charge u r a b i:ℕ):ℝ)
      ≤ ((a+b).choose k:ℝ)*u.price (min k (a+b-k)) := by
    exact_mod_cast slice_sum hh a b k hn hk'
  rw [mass,mul_right_comm _ (_^2),← mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg _))
  rw [Nat.cast_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(slice_mem.mp hi).2.2,Nat.cast_mul,Nat.cast_mul]

end Strichartz.Free.Stability.Hermite.Outer
