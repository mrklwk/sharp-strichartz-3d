module

public import Strichartz.ResolventCertificate32
import all Strichartz.ResolventCertificate32
public import Strichartz.OuterKraw
import all Strichartz.OuterKraw

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Short arithmetic interfaces for the residual certificates. -/
namespace Strichartz.Med.Resolvent33
open Finset Free.Stability.Hermite

theorem sum_fin (n : ℕ) (v : ℕ → ℤ) :
    (∑ i : Fin n, v i)=Medium.total n v := by
  rw [Medium.total_eq,Fin.sum_univ_eq_sum_range]

theorem sum_box (a b : ℕ) (v : ℕ → ℕ → ℤ) :
    (∑ i : Fin (a+1) × Fin (b+1), v i.1 i.2)=
      Medium.total (a+1) (fun i => Medium.total (b+1) (v i)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_fin]
  exact sum_fin (a+1) (fun i => Medium.total (b+1) (v i))

theorem kZ_rec (n r k : ℕ) (hk : k<n) :
    ((n-k:ℕ):ℤ)*Medium.kZ n (k+1) r =
      ((n:ℤ)-2*r)*Medium.kZ n k r-k*Medium.kZ n (k-1) r := by
  apply Int.cast_injective (α:=ℝ)
  push_cast
  simp only [Medium.kZ_cast]
  exact Outer.K_rec n r k hk

theorem kZ_zero (n r : ℕ) : Medium.kZ n 0 r=(n.choose r:ℤ) := by
  apply Int.cast_injective (α:=ℝ)
  rw [Medium.kZ_cast,K_first]
  rfl

theorem kZ_unique (n r : ℕ) (v : ℕ → ℤ)
    (h0 : v 0=(n.choose r:ℤ))
    (hs : ∀ k<n,((n-k:ℕ):ℤ)*v (k+1)=((n:ℤ)-2*r)*v k-k*v (k-1)) :
    ∀ k≤n,v k=Medium.kZ n k r := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero => exact h0.trans (kZ_zero n r).symm
    | succ k =>
      have h := hs k (by omega)
      have hp := kZ_rec n r k (by omega)
      rw [ih k (by omega) (by omega)] at h
      by_cases hk0 : k=0
      · subst k
        simp only [Nat.cast_zero,zero_mul,sub_zero] at h hp
        exact mul_left_cancel₀ (by exact_mod_cast (show n≠0 by omega)) (h.trans hp.symm)
      · rw [ih (k-1) (by omega) (by omega)] at h
        exact mul_left_cancel₀ (by exact_mod_cast (show n-k≠0 by omega)) (h.trans hp.symm)

theorem kZ_table (n m : ℕ) (v : ℕ → ℕ → ℤ)
    (h0 : ∀ r : Fin m,v 0 r=(Nat.fast_choose n r:ℤ))
    (hs : ∀ k : Fin n,∀ r : Fin m,
      ((n-k:ℕ):ℤ)*v (k+1) r=((n:ℤ)-2*r)*v k r-k*v (k-1) r) :
    ∀ k : Fin (n+1),∀ r : Fin m,v k r=Medium.kZ n k r := by
  intro k r
  apply kZ_unique n r (fun i => v i r)
  · simpa only [Nat.choose_eq_fast_choose] using h0 r
  · intro i hi
    exact hs ⟨i,hi⟩ r
  · omega

#print axioms kZ_table
end Strichartz.Med.Resolvent33
