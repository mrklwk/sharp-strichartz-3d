module

public import Strichartz.BasisColumn
import all Strichartz.BasisColumn

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Odd difference columns lie in the collision complement

Particle exchange reverses both indices. The generating polynomials give
the sign of each reversal, so a column with odd total difference degree
is orthogonal to every identical product and hence to the Gaussian span.
-/
noncomputable section
open Finset Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Hermite
open ProductL2

open Polynomial in
private theorem coeff_neg_comp (p : ℝ[X]) (r : ℕ) :
    (p.comp (-X)).coeff r = (-1:ℝ)^r * p.coeff r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp,neg_pow,
      ← map_one (C : ℝ →+* ℝ[X]),← map_neg,← map_pow,← mul_assoc,← map_mul,
      coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    by_cases h : r = n
    · subst r
      simp [mul_comm]
    · simp [h]

open Polynomial in
theorem K_rev {n i : ℕ} (hi : i ≤ n) (r : ℕ) :
    K n (n-i) r = (-1:ℝ)^r * K n i r := by
  have h : gen n (n-i) = (gen n i).comp (-X) := by
    rw [gen,gen,mul_comp,pow_comp,pow_comp,sub_comp,add_comp,one_comp,X_comp,
      sub_neg_eq_add,← sub_eq_add_neg,Nat.sub_sub_self hi,mul_comm]
  rw [K,K,h,coeff_neg_comp]

theorem R_rev {n i : ℕ} (hi : i ≤ n) (r : ℕ) :
    R n (n-i) r = (-1:ℝ)^r * R n i r := by
  rw [R,R,K_rev hi,Nat.choose_symm hi]
  ring

theorem W_rev {t i : Index} (hi : i ∈ box t.1 t.2) (k : Index) :
    W t (other t.1 t.2 i) k = (-1:ℝ)^(k.1+k.2) * W t i k := by
  simp only [box,mem_product,mem_range_succ_iff] at hi
  simp only [W,other,R_rev hi.1,R_rev hi.2,pow_add]
  ring

private theorem reverse_twice {t i : Index} (hi : i ∈ box t.1 t.2) :
    other t.1 t.2 (other t.1 t.2 i) = i := by
  simp only [box,mem_product,mem_range_succ_iff] at hi
  simp only [other,Nat.sub_sub_self hi.1,Nat.sub_sub_self hi.2]

theorem column_exchange (e : Index → PlaneH) (t k : Index) (x y : PlaneH) :
    ⟪tensor x y,pairColumn e t k⟫_ℂ =
      (-1:ℂ)^(k.1+k.2) * ⟪tensor y x,pairColumn e t k⟫_ℂ := by
  have hm : ∀ i ∈ box t.1 t.2, other t.1 t.2 i ∈ box t.1 t.2 := by
    intro i _
    simp only [box,other,mem_product,mem_range_succ_iff,Nat.sub_le,and_self]
  simp only [pairColumn,inner_sum,inner_smul_right,inner_tensor,mul_sum]
  refine (sum_nbij' (other t.1 t.2) (other t.1 t.2) hm hm
    (fun _ hi => reverse_twice hi) (fun _ hi => reverse_twice hi) ?_).symm
  intro i hi
  rw [W_rev hi k,reverse_twice hi,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one]
  ring

theorem odd_column (e : Index → PlaneH) (t k : Index) (ho : Odd (k.1+k.2)) :
    Q (pairColumn e t k) = pairColumn e t k := by
  rw [Q,starProjection_eq_self_iff,Collision.sub,orthogonal_closure,mem_orthogonal]
  have hs : span ℂ (gaussianPair Plane₂) ≤ (ℂ ∙ pairColumn e t k)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨v,_,rfl⟩
    rw [SetLike.mem_coe,mem_orthogonal_singleton_iff_inner_left]
    have h := column_exchange e t k v v
    rw [ho.neg_one_pow,neg_one_mul] at h
    exact (mul_eq_zero.mp (show (2:ℂ) * ⟪tensor v v,pairColumn e t k⟫_ℂ = 0 by
      rw [two_mul,← sub_neg_eq_add,← h,sub_self])).resolve_left (by norm_num)
  exact fun _ hx => mem_orthogonal_singleton_iff_inner_left.mp (hs hx)

end Strichartz.Free.Stability.Hermite
