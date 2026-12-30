module

public import Strichartz.HermiteExact
import all Strichartz.HermiteExact

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Symmetric angular majorants. At fixed degree, the weighted
hypergeometric mean of a function increasing toward the center is
largest for two equal populations of the least admissible total size. -/
namespace Strichartz.Free.Stability.Hermite.Outer
open Finset

def mix (a b k : ℕ) (v : ℕ → ℕ) :=
  ∑ i ∈ antidiagonal k, a.choose i.1 * b.choose i.2 * v (min i.1 i.2)

theorem reflect (k : ℕ) (f : Index → ℕ) :
    ∑ i ∈ antidiagonal k, f i.swap = ∑ i ∈ antidiagonal k, f i := by
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Prod.swap_prod_mk]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub_one,Nat.sub_sub_self (mem_range_succ_iff.mp hi)]

theorem mix_comm (a b k : ℕ) (v : ℕ → ℕ) : mix a b k v = mix b a k v := by
  unfold mix
  conv_rhs => rw [← reflect]
  simp only [Prod.fst_swap,Prod.snd_swap,min_comm,mul_comm]

theorem choose_compare {a b s t : ℕ} (h : b ≤ a) (hs : s ≤ t) :
    a.choose s * b.choose t ≤ a.choose t * b.choose s := by
  by_cases ht : b < t
  · simp [Nat.choose_eq_zero_of_lt ht]
  apply le_of_mul_le_mul_right _ (Nat.choose_pos hs)
  rw [mul_assoc,Nat.choose_mul hs,mul_assoc (a.choose t),mul_left_comm (a.choose t), Nat.choose_mul hs]
  rw [mul_left_comm (b.choose s),← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

theorem mix_succ (a b k : ℕ) (v : ℕ → ℕ) :
    mix (a+1) b (k+1) v = mix a b (k+1) v +
    ∑ i ∈ antidiagonal k, a.choose i.1*b.choose i.2*v (min (i.1+1) i.2) := by
  unfold mix
  rw [Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ (f := fun i =>
      a.choose i.1*b.choose i.2*v (min i.1 i.2))]
  simp only [Nat.choose_zero_right,Nat.choose_succ_succ',add_mul,sum_add_distrib]
  omega

theorem mix_step (a b k : ℕ) (h : b ≤ a) (v : ℕ → ℕ)
    (hv : ∀ i, i < k/2 → v i ≤ v (i+1)) :
    mix (a+1) b k v ≤ mix a (b+1) k v := by
  cases k with
  | zero => simp [mix]
  | succ k =>
    rw [mix_succ,mix_comm a (b+1),mix_succ,mix_comm b a]
    refine Nat.add_le_add_left ?_ _
    let f := fun (i : Index) => a.choose i.1*b.choose i.2*v (min (i.1+1) i.2)
    let g := fun (i : Index) => b.choose i.1*a.choose i.2*v (min (i.1+1) i.2)
    have he (s t : ℕ) (ht : s ≤ t) (he : s+t=k) :
        f (s,t) + f (t,s) ≤ g (s,t) + g (t,s) := by
      dsimp only [f,g]
      have hn : v (min (t+1) s) ≤ v (min (s+1) t) := by
        rcases ht.eq_or_lt with rfl | h'
        · exact le_rfl
        rw [min_eq_right (by omega),min_eq_left (by omega)]
        exact hv s (by omega)
      have hc := choose_compare h ht
      nlinarith only [
        congrArg (· * v (min (s+1) t)) (Nat.sub_add_cancel hc),
        congrArg (· * v (min (t+1) s)) (Nat.sub_add_cancel hc),
        Nat.mul_le_mul_left (a.choose t*b.choose s-a.choose s*b.choose t) hn]
    have hh : ∑ i ∈ antidiagonal k, (f i + f i.swap) ≤
        ∑ i ∈ antidiagonal k, (g i + g i.swap) := by
      refine sum_le_sum ?_
      rintro ⟨s,t⟩ hi
      have hh := mem_antidiagonal.mp hi
      rcases le_total s t with hs|hs
      · exact he s t hs hh
      rw [add_comm,add_comm (g _)]
      exact he t s hs ((Nat.add_comm _ _).trans hh)
    rw [sum_add_distrib,sum_add_distrib,reflect,reflect] at hh
    exact le_of_mul_le_mul_left (by simpa only [two_mul] using hh :
      2*(∑ i ∈ antidiagonal k, f i) ≤ 2*(∑ i ∈ antidiagonal k, g i)) (by decide)


theorem center (L k : ℕ) (v : ℕ → ℕ) (hv : ∀ i, i < k/2 → v i ≤ v (i+1))
    (a b : ℕ) (h : a+b=2*L) : mix a b k v ≤ mix L L k v := by
  have ht (m : ℕ) (a b : ℕ) (hn : a+b=2*L) (hm : L ≤ a) (he : a=L+m) :
      mix a b k v ≤ mix L L k v := by
    induction m generalizing a b with
    | zero => rw [show a=L by omega,show b=L by omega]
    | succ m ih =>
      rw [show a=L+m+1 by omega]
      exact (mix_step _ _ k (by omega) v hv).trans (ih _ _ (by omega) (by omega) rfl)
  rcases le_total L a with ha|ha
  · exact ht (a-L) a b h ha (by omega)
  rw [mix_comm]
  exact ht (b-L) b a (by omega) (by omega) (by omega)

theorem delete (a i : ℕ) :
    (a-i)*a.choose i = a*(a-1).choose i := by
  rcases a with _|a
  · simp
  rw [Nat.succ_sub_one,mul_comm _ (a.choose i),Nat.choose_mul_succ_eq, mul_comm ((a+1).choose i)]

theorem mix_delete (a b k : ℕ) (v : ℕ → ℕ) :
    (a+b-k)*mix a b k v = a*mix (a-1) b k v + b*mix a (b-1) k v := by
  simp only [mix,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨s,t⟩ hi
  have hh : s+t=k := mem_antidiagonal.mp hi
  by_cases ha : a < s
  · simp [Nat.choose_eq_zero_of_lt ha,Nat.choose_eq_zero_of_lt (show a-1<s by omega)]
  by_cases hb : b < t
  · simp [Nat.choose_eq_zero_of_lt hb,Nat.choose_eq_zero_of_lt (show b-1<t by omega)]
  dsimp only
  rw [show a+b-k=a-s+(b-t) by omega,add_mul]
  congr 1
  · simp only [← mul_assoc,delete]
  · rw [← mul_assoc,← mul_assoc b,mul_left_comm (b-t),mul_left_comm b,delete]

theorem balanced (L k : ℕ) (hk : k < 2*L) (v : ℕ → ℕ)
    (hv : ∀ i, i < k/2 → v i ≤ v (i+1)) (A : ℕ)
    (hc : mix L L k v ≤ (2*L).choose k*A)
    (a b : ℕ) (hn : 2*L ≤ a+b) : mix a b k v ≤ (a+b).choose k*A := by
  generalize he : a+b=n at hn ⊢
  induction n, hn using Nat.le_induction generalizing a b with
  | base => exact (center L k v hv a b he).trans hc
  | succ n hn ih =>
    apply le_of_mul_le_mul_left _ (show 0 < n+1-k by omega)
    rw [← he,mix_delete,← mul_assoc,delete,he,Nat.add_sub_cancel]
    have h₁ : a*mix (a-1) b k v ≤ a*(n.choose k*A) := by
      by_cases ha : a = 0
      · simp [ha]
      exact Nat.mul_le_mul_left _ (ih _ _ (by omega))
    have h₂ : b*mix a (b-1) k v ≤ b*(n.choose k*A) := by
      by_cases hb : b = 0
      · simp [hb]
      exact Nat.mul_le_mul_left _ (ih _ _ (by omega))
    simpa only [← add_mul,he,← mul_assoc] using Nat.add_le_add h₁ h₂

end Strichartz.Free.Stability.Hermite.Outer
