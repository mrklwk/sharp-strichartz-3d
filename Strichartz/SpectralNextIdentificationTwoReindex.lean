module

public import Strichartz.SpectralNextIdentificationTwoRadius
import all Strichartz.SpectralNextIdentificationTwoRadius
public import Strichartz.SpectralNextIdentificationTwoProduct
import all Strichartz.SpectralNextIdentificationTwoProduct

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact finite bijection between the two multinomial indices and
one four-coordinate contraction index. -/
noncomputable section
open Finset MvPolynomial
namespace Strichartz.SpectralNextIdentificationTwo
open SpectralNextTwo
set_option maxHeartbeats 2000000

abbrev SplitIndex := Σ _ : ℕ,(Fin 2 → ℕ) × (Fin 2 → ℕ)

def splitIndices (N : ℕ) : Finset SplitIndex :=
  (range (N/2+1)).sigma fun k =>
    (piAntidiag (univ : Finset (Fin 2)) k) ×ˢ (piAntidiag (univ : Finset (Fin 2)) k)

def splitValid (n m : Fin 2 →₀ ℕ) (s : SplitIndex) : Prop :=
  shift s.2.1≤n ∧ m=n-shift s.2.1+shift s.2.2

def residual (n : Fin 2 →₀ ℕ) (s : SplitIndex) : Fin 2 → ℕ :=
  fun i => (n-shift s.2.1) i

def contractionGood (n m : Fin 2 →₀ ℕ) (r : Fin 2 → ℕ) : Prop :=
  ∀ i,r i≤n i ∧ r i≤m i ∧ (n i-r i)%2=0 ∧ (m i-r i)%2=0

def asFS (r : Fin 2 → ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm r

def halfDifference (n : Fin 2 →₀ ℕ) (r : Fin 2 → ℕ) : Fin 2 → ℕ :=
  fun i => (n i-r i)/2

@[simp] theorem asFS_apply (r : Fin 2 → ℕ) (i : Fin 2) : asFS r i=r i := rfl

theorem degree_add (n m : Fin 2 →₀ ℕ) : degree (n+m)=degree n+degree m := by
  simp [degree,Finset.sum_add_distrib]

theorem degree_shift (v : Fin 2 → ℕ) : degree (shift v)=2*∑ i : Fin 2,v i := by
  simp only [degree,shift_apply,Finset.mul_sum]

theorem mem_splitIndices (N : ℕ) (s : SplitIndex) :
    s ∈ splitIndices N ↔ s.1≤N/2 ∧ (∑ i : Fin 2,s.2.1 i)=s.1 ∧
      (∑ i : Fin 2,s.2.2 i)=s.1 := by
  simp [splitIndices,mem_piAntidiag,Nat.lt_succ_iff]

theorem valid_residual_good {n m : Fin 2 →₀ ℕ} {s : SplitIndex}
    (h : splitValid n m s) : contractionGood n m (residual n s) := by
  intro i
  have hu : 2*s.2.1 i≤n i := by simpa only [shift_apply] using h.1 i
  have hm := congrArg (fun a : Fin 2 →₀ ℕ => a i) h.2
  simp only [Finsupp.add_apply,Finsupp.coe_tsub,Pi.sub_apply,shift_apply] at hm
  simp only [residual,Finsupp.coe_tsub,Pi.sub_apply,shift_apply]
  omega

theorem contraction_nonzero_good {n m : Fin 2 →₀ ℕ} {r : Fin 2 → ℕ}
    (hr : r ∈ contractionBox n) (h : contractionTerm (3/5) (1/5) n m r≠0) :
    contractionGood n m r := by
  intro i
  refine ⟨(mem_contractionBox n r).mp hr i,?_,?_,?_⟩
  · by_contra he
    exact h (contraction_term_zero_of_excess _ _ _ _ _ i (by omega))
  · by_contra he
    exact h (contraction_term_zero_of_left_odd _ _ _ _ _ i he)
  · by_contra he
    exact h (contraction_term_zero_of_right_odd _ _ _ _ _ i he)

theorem split_residual_injective {N : ℕ} {n m : Fin 2 →₀ ℕ}
    {s t : SplitIndex} (hs : s ∈ splitIndices N) (ht : t ∈ splitIndices N)
    (hsv : splitValid n m s) (htv : splitValid n m t)
    (he : residual n s=residual n t) : s=t := by
  rcases s with ⟨k,u,v⟩
  rcases t with ⟨l,w,z⟩
  have hu : u=w := by
    funext i
    have hsui : 2*u i≤n i := by simpa only [shift_apply] using hsv.1 i
    have htui : 2*w i≤n i := by simpa only [shift_apply] using htv.1 i
    have hh := congrFun he i
    simp only [residual,Finsupp.coe_tsub,Pi.sub_apply,shift_apply] at hh
    omega
  have hv : v=z := by
    funext i
    have h₁ := congrArg (fun a : Fin 2 →₀ ℕ => a i) hsv.2
    have h₂ := congrArg (fun a : Fin 2 →₀ ℕ => a i) htv.2
    simp only [Finsupp.add_apply,Finsupp.coe_tsub,Pi.sub_apply,shift_apply] at h₁ h₂
    simp only [hu] at h₁
    omega
  have hk := (mem_splitIndices N ⟨k,u,v⟩).mp hs
  have hl := (mem_splitIndices N ⟨l,w,z⟩).mp ht
  have hkl : k=l := by
    calc k=(∑ i : Fin 2,u i) := hk.2.1.symm
         _=(∑ i : Fin 2,w i) := congrArg (fun f : Fin 2 → ℕ => ∑ i,f i) hu
         _=l := hl.2.1
  cases hkl
  cases hu
  cases hv
  rfl

theorem good_decomposition {n m : Fin 2 →₀ ℕ} {r : Fin 2 → ℕ}
    (h : contractionGood n m r) :
    n=asFS r+shift (halfDifference n r) ∧ m=asFS r+shift (halfDifference m r) := by
  constructor <;> ext i <;>
    simp only [Finsupp.add_apply,asFS_apply,shift_apply,halfDifference]
  · have hi := h i
    omega
  · have hi := h i
    omega

theorem good_has_split {N : ℕ} {n m : Fin 2 →₀ ℕ} {r : Fin 2 → ℕ}
    (hn : degree n=N) (hm : degree m=N) (h : contractionGood n m r) :
    ∃ s ∈ splitIndices N,splitValid n m s ∧ residual n s=r := by
  let u := halfDifference n r
  let v := halfDifference m r
  let k := ∑ i : Fin 2,u i
  have he := good_decomposition h
  have hn' : N=degree (asFS r)+2*k := by
    rw [←hn,he.1,degree_add,degree_shift]
  have hm' : N=degree (asFS r)+2*∑ i : Fin 2,v i := by
    rw [←hm,he.2,degree_add,degree_shift]
  have hv : (∑ i : Fin 2,v i)=k := by omega
  have hnu : n=asFS r+shift u := he.1
  have hmv : m=asFS r+shift v := he.2
  have hsub : n-shift u=asFS r :=
    (congrArg (fun a : Fin 2 →₀ ℕ => a-shift u) hnu).trans
      (add_tsub_cancel_right _ _)
  refine ⟨⟨k,u,v⟩,?_,?_,?_⟩
  · apply (mem_splitIndices N _).mpr
    change k≤N/2 ∧ (∑ i : Fin 2,u i)=k ∧ (∑ i : Fin 2,v i)=k
    exact ⟨by omega,rfl,hv⟩
  · constructor
    · exact hnu ▸ le_add_left le_rfl
    · change m=n-shift u+shift v
      rw [hsub]
      exact hmv
  · funext i
    change (n-shift u) i=r i
    rw [hsub]
    rfl

end Strichartz.SpectralNextIdentificationTwo
