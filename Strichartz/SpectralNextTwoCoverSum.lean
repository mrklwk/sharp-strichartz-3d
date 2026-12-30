module

public import Strichartz.SpectralNextTwoCover
import all Strichartz.SpectralNextTwoCover

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A finite positive Schur candidate with uniform high-degree bound. -/
noncomputable section
open Finset MvPolynomial
namespace Strichartz.SpectralNextTwo

theorem degree_smul_add (k e : Fin 2 →₀ ℕ) : degree (2 • k+e)=2*degree k+degree e := by
  simp only [degree,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]

theorem radial_coefficient_outside (a : ℕ) (e n : Fin 2 →₀ ℕ)
    (hn : ¬∃ k : Fin 2 →₀ ℕ,n=2 • k+e) : ((radial a e)).coeff n=0 := by
  have hz := square_shift_coefficient_zero ((∑ i : Fin 2,(X i:Poly))^a) e n hn
  simpa only [map_pow,expanded_radius,radial] using hz

theorem radial_degree_support (a : ℕ) (e n : Fin 2 →₀ ℕ)
    (hn : ((radial a e)).coeff n≠0) : degree n=2*a+degree e := by
  have hx : ∃ k : Fin 2 →₀ ℕ,n=2 • k+e := by
    by_contra h
    exact hn (radial_coefficient_outside a e n h)
  obtain ⟨k,rfl⟩ := hx
  rw [radial_coefficient] at hn
  by_cases hk : degree k=a
  · rw [degree_smul_add,hk]
  · simp [hk] at hn

theorem cover_degree_support (m n : Fin 2 →₀ ℕ) (hn : ((cover m)).coeff n≠0) :
    degree n=degree m := by
  rw [parity_degree m]
  exact radial_degree_support _ _ _ hn

theorem laplacian_add (p q : Poly) : laplacian (p+q)=laplacian p+laplacian q := by
  simp [laplacian,map_add,sum_add_distrib]

theorem iterated_laplacian_add (k : ℕ) (p q : Poly) :
    laplacian^[k] (p+q)=laplacian^[k] p+laplacian^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,laplacian_add]

theorem gaussianBlock_zero (q : ℝ) (N : ℕ) : gaussianBlock q N 0=0 := by
  have hi (k : ℕ) : laplacian^[k] 0=0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,laplacian_zero]
  simp [gaussianBlock,hi]

theorem gaussianBlock_add (q : ℝ) (N : ℕ) (p r : Poly) :
    gaussianBlock q N (p+r)=gaussianBlock q N p+gaussianBlock q N r := by
  simp only [gaussianBlock,iterated_laplacian_add,mul_add,sum_add_distrib]

theorem gaussianBlock_sum {ι : Type*} (q : ℝ) (N : ℕ) (S : Finset ι) (p : ι → Poly) :
    gaussianBlock q N (∑ i ∈ S,p i)=∑ i ∈ S,gaussianBlock q N (p i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [gaussianBlock_zero]
  | @insert i S hi ih => simp [hi,gaussianBlock_add,ih]

def blockCover (S : Finset (Fin 2 →₀ ℕ)) : Poly := ∑ m ∈ S,cover m

theorem blockCover_nonneg (S : Finset (Fin 2 →₀ ℕ)) (n : Fin 2 →₀ ℕ) :
    0≤((blockCover S)).coeff n := by
  simp only [blockCover,coeff_sum]
  exact sum_nonneg fun m _ => cover_coefficient_nonneg m n

theorem blockCover_pos (S : Finset (Fin 2 →₀ ℕ)) (n : Fin 2 →₀ ℕ) (hn : n ∈ S) :
    0<((blockCover S)).coeff n := by
  simp only [blockCover,coeff_sum]
  exact sum_pos' (fun m _ => cover_coefficient_nonneg m n) ⟨n,hn,cover_coefficient_pos n⟩

theorem blockCover_degree_support (S : Finset (Fin 2 →₀ ℕ)) (N : ℕ)
    (hN : ∀ m ∈ S,degree m=N) (n : Fin 2 →₀ ℕ) (hn : degree n≠N) :
    ((blockCover S)).coeff n=0 := by
  simp only [blockCover,coeff_sum]
  apply sum_eq_zero
  intro m hm
  by_contra h
  exact hn ((cover_degree_support m n h).trans (hN m hm))

theorem blockCover_bound (S : Finset (Fin 2 →₀ ℕ)) (N : ℕ) (B : ℝ)
    (hN : ∀ m ∈ S,degree m=N)
    (hb : ∀ m ∈ S,∀ n,((gaussianBlock (3/5) (degree m) (cover m))).coeff n≤B*((cover m)).coeff n)
    (n : Fin 2 →₀ ℕ) :
    ((gaussianBlock (3/5) N (blockCover S))).coeff n≤B*((blockCover S)).coeff n := by
  simp only [blockCover,gaussianBlock_sum,coeff_sum,mul_sum]
  apply sum_le_sum
  intro m hm
  rw [←hN m hm]
  exact hb m hm n

theorem blockCover_five (S : Finset (Fin 2 →₀ ℕ)) (N : ℕ)
    (hN : ∀ m ∈ S,degree m=N) (hhigh : 5≤N) (n : Fin 2 →₀ ℕ) :
    ((gaussianBlock (3/5) N (blockCover S))).coeff n≤(9/25:ℝ)*((blockCover S)).coeff n := by
  exact blockCover_bound S N (9/25) hN (fun m hm n => cover_coefficient_five m n (by rw [hN m hm]; exact hhigh)) n

theorem blockCover_six (S : Finset (Fin 2 →₀ ℕ)) (N : ℕ)
    (hN : ∀ m ∈ S,degree m=N) (hhigh : 6≤N) (n : Fin 2 →₀ ℕ) :
    ((gaussianBlock (3/5) N (blockCover S))).coeff n≤(161/500:ℝ)*((blockCover S)).coeff n := by
  exact blockCover_bound S N (161/500) hN (fun m hm n => cover_coefficient_six m n (by rw [hN m hm]; exact hhigh)) n

end Strichartz.SpectralNextTwo
