module

public import Strichartz.SignPlaneKernel
import all Strichartz.SignPlaneKernel
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import all Mathlib.Analysis.Normed.Ring.InfiniteSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Bivariate exponential generating function of the diagonal Schur entries

The common binomial count k lowers both powers by k. The two residual
counts are independent exponential indices. The common count contributes
the series with denominator (k!)². Absolute convergence holds for all
complex parameters, and no restriction on the real dilation is needed.
-/
noncomputable section
open Finset
namespace Strichartz.Projection.Schur

private theorem entry_reverse (p : ℝ) {i j : ℕ} (h : i ≤ j) :
    entry p (j-i) i i = ∑ k ∈ range (i+1), atom p i (i-k) * atom p j (j-k) := by
  rw [entry,Nat.add_sub_of_le h]
  have he := sum_range_reflect (fun t => atom p i t * atom p j (t+(j-i))) (i+1)
  rw [Nat.add_sub_cancel] at he
  rw [← he]
  exact sum_congr rfl fun k hk => by
    rw [show i-k+(j-i) = j-k by have := mem_range.mp hk; omega]

theorem entry_common (p : ℝ) (i j : ℕ) :
    entry p (max i j - min i j) (min i j) (min i j) =
      ∑ k ∈ range (min i j + 1), atom p i (i-k) * atom p j (j-k) := by
  rcases le_total i j with h|h
  · rw [max_eq_right h,min_eq_left h,entry_reverse p h]
  · rw [max_eq_left h,min_eq_right h,entry_reverse p h]
    exact sum_congr rfl fun k _ => mul_comm _ _

private theorem atom_factor (p : ℝ) (x : ℂ) {i k : ℕ} (hk : k ≤ i) :
    (atom p i (i-k):ℂ) * (x^i / i.factorial) =
      ((1-(p:ℂ))*x)^(i-k) / (i-k).factorial * (((p:ℂ)*x)^k / k.factorial) := by
  have h : (i.factorial:ℂ) =
      (i.choose k:ℂ) * k.factorial * (i-k).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm
  have hc : (i.choose k:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hf (n : ℕ) : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [atom,Nat.choose_symm hk,Nat.sub_sub_self hk]
  push_cast
  rw [h,show x^i = x^(i-k) * x^k by rw [← pow_add,Nat.sub_add_cancel hk],mul_pow,mul_pow]
  field_simp [hf]

theorem entry_convolution (p : ℝ) (A B : ℂ) (i j : ℕ) :
    (entry p (max i j - min i j) (min i j) (min i j):ℂ) *
      (A^i / i.factorial) * (B^j / j.factorial) =
    ∑ k ∈ range (min i j+1),
      (((1-(p:ℂ))*A)^(i-k) / (i-k).factorial *
       (((1-(p:ℂ))*B)^(j-k) / (j-k).factorial)) *
      (((p:ℂ)^2*A*B)^k / (k.factorial:ℂ)^2) := by
  rw [entry_common,Complex.ofReal_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hi,hj⟩ := le_min_iff.mp (mem_range_succ_iff.mp hk)
  rw [Complex.ofReal_mul,mul_right_comm _ (_ : ℂ) (A^i / i.factorial),
    mul_assoc _ (atom p j (j-k):ℂ),atom_factor p A hi,atom_factor p B hj,
    mul_mul_mul_comm]
  congr 1
  rw [div_mul_div_comm,← mul_pow,← sq]
  rw [show (p:ℂ)*A*(p*B) = (p:ℂ)^2*A*B by ring]

private def countEquiv : (Σ t : ℕ × ℕ, ↥(range (min t.1 t.2 + 1))) ≃ (ℕ × ℕ) × ℕ where
  toFun t := ((t.1.1 - t.2.val,t.1.2 - t.2.val),t.2.val)
  invFun a := ⟨(a.1.1 + a.2,a.1.2 + a.2),a.2,by simp⟩
  left_inv := by
    rintro ⟨⟨i,j⟩,⟨k,hk⟩⟩
    obtain ⟨hi,hj⟩ := le_min_iff.mp (mem_range_succ_iff.mp hk)
    apply Sigma.ext
    · simp [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]
    · exact (Subtype.heq_iff_coe_eq (by simp [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj])).mpr rfl
  right_inv := by rintro ⟨⟨i,j⟩,k⟩; simp

private theorem exponential_sum (x : ℂ) :
    HasSum (fun n : ℕ => x^n / n.factorial) (Complex.exp x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem product_sum {ι κ : Type} {f : ι → ℂ} {g : κ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun k : ι × κ => f k.1 * g k.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

theorem common_summable (z : ℂ) :
    Summable (fun k : ℕ => z^k / (k.factorial:ℂ)^2) := by
  have h := (product_sum (exponential_sum z) (exponential_sum 1)).summable
  have hd := h.comp_injective (i := fun k : ℕ => (k,k)) (fun _ _ he => congrArg Prod.fst he)
  simpa only [Function.comp_def,div_mul_div_comm,one_pow,mul_one,sq] using hd

theorem entry_kernel (p : ℝ) (A B : ℂ) :
    HasSum (fun t : ℕ × ℕ =>
      (entry p (max t.1 t.2 - min t.1 t.2) (min t.1 t.2) (min t.1 t.2):ℂ) *
        (A^t.1 / t.1.factorial) * (B^t.2 / t.2.factorial))
      (Complex.exp ((1-(p:ℂ))*(A+B)) *
        ∑' k : ℕ, ((p:ℂ)^2*A*B)^k / (k.factorial:ℂ)^2) := by
  rw [mul_add,Complex.exp_add]
  have h := product_sum (product_sum (exponential_sum ((1-(p:ℂ))*A))
    (exponential_sum ((1-(p:ℂ))*B))) (common_summable ((p:ℂ)^2*A*B)).hasSum
  apply (countEquiv.hasSum_iff.mpr h).sigma
  intro t
  rw [entry_convolution,← sum_coe_sort]
  exact hasSum_fintype _

end Strichartz.Projection.Schur
