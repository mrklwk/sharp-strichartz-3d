module

public import Strichartz.ResolventProducts33
import all Strichartz.ResolventProducts33

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! An integer-only certificate: residual squares are bounded componentwise,
so no sum of rational numbers with unrelated denominators is evaluated. -/
namespace Strichartz.Med.Resolvent33
open Finset Free.Stability.Hermite Strichartz.Med.Resolvent32

theorem residual_component (D S R E : ℚ) (hD : 0<D) (hS : 0<S)
    (h : R^2≤D*E) : D*(R/(S*D))*(R/(S*D))≤E/S^2 := by
  calc
    _ = (R^2/D)/S^2 := by field_simp
    _ ≤ E/S^2 := div_le_div_of_nonneg_right
      ((div_le_iff₀ hD).mpr (by simpa only [mul_comm] using h)) (sq_nonneg S)

theorem scalar_integer (γ S τ u v e : ℚ) (hγ : 0<γ) (hS : 0<S)
    (h : τ*(γ*S*u+γ*v+e)≤γ*S^2) :
    τ*(u/S+v/S^2+e/(γ*S^2))≤1 := by
  calc
    _ = (τ*(γ*S*u+γ*v+e))/(γ*S^2) := by field_simp
    _ ≤ 1 := (div_le_iff₀ (by positivity : 0<γ*S^2)).mpr (by simpa using h)

theorem integral_certificate (a b M q ce S : ℕ)
    (full : ℕ → ℕ → ℕ) (c : Points a b → ℕ)
    (v t R E : Col a b → ℤ) (y : Points a b → ℤ)
    (hS : 0<S) (hc : ∀ i,c i≤q) (hq : q<M)
    (hsplit : ∀ i : Points a b,full i.1 i.2=c i+
      (if i=first a b then ce else 0)+(if i=last a b then ce else 0))
    (hforward : ∀ i,(∑ j : Col a b,f a b i j*v j)=y i)
    (hback : ∀ j,(∑ i : Points a b,(p a b i:ℤ)*c i*f a b i j*y i)=t j)
    (hres : ∀ j,(M:ℤ)*2^(a+b)*d a b j*v j-t j=(S:ℤ)*d a b j-R j)
    (hbound : ∀ j,R j^2≤(d a b j:ℤ)*E j)
    (hcert : (2*ce:ℤ)*(((M:ℤ)-q)*2^(a+b)*S*(∑ j : Col a b,(d a b j:ℤ)*v j)+
      ((M:ℤ)-q)*2^(a+b)*(∑ j : Col a b,R j*v j)+(∑ j : Col a b,E j))≤
        ((M:ℤ)-q)*2^(a+b)*S^2) :
    Medium.Contra a b M (fun i => full i.1 i.2) := by
  let γ : ℚ := ((M:ℚ)-q)*2^(a+b)
  let r : Col a b → ℚ := fun j => (R j:ℚ)/((S:ℚ)*d a b j)
  let ρ : ℚ := ((∑ j : Col a b,E j:ℤ):ℚ)/(γ*(S:ℚ)^2)
  have hγ : 0<γ := mul_pos (sub_pos.mpr (by exact_mod_cast hq)) (by positivity)
  have hSq : 0<(S:ℚ) := by exact_mod_cast hS
  have hd (j : Col a b) : 0<(d a b j:ℚ) := by
    have hj : (j:ℕ)≤min a b := by have := j.isLt; omega
    have ha : 0<a.choose j := Nat.choose_pos (hj.trans (min_le_left _ _))
    have hb : 0<b.choose j := Nat.choose_pos (hj.trans (min_le_right _ _))
    exact_mod_cast Nat.mul_pos ha hb
  apply certified a b M q ce full c
    (fun j => (v j:ℚ)/S) (fun j => (t j:ℚ)/S) r (fun i => (y i:ℚ)/S) ρ hc hq hsplit
  · intro i
    rw [divided_dot,hforward]
  · intro j
    have h := divided_dot (fun i : Points a b => (p a b i:ℤ)*c i*f a b i j) y S
    rw [hback] at h
    simpa only [Int.cast_mul,Int.cast_natCast] using h
  · intro j
    have h : (M:ℚ)*2^(a+b)*d a b j*(v j:ℚ)-(t j:ℚ)=
        (S:ℚ)*d a b j-(R j:ℚ) := by exact_mod_cast hres j
    dsimp only [r]
    field_simp [ne_of_gt (hd j)]
    nlinarith only [h]
  · have ht : (∑ j : Col a b,(d a b j:ℚ)*r j*r j)≤
        ((∑ j : Col a b,E j:ℤ):ℚ)/(S:ℚ)^2 := by
      rw [Int.cast_sum,sum_div]
      apply sum_le_sum
      intro j _
      exact residual_component _ _ _ _ (hd j) hSq (by exact_mod_cast hbound j)
    have he : γ*ρ=((∑ j : Col a b,E j:ℤ):ℚ)/(S:ℚ)^2 := by
      dsimp only [ρ]
      field_simp
    exact ht.trans_eq he.symm
  · have huv : (∑ j : Col a b,(d a b j:ℚ)*((v j:ℚ)/S))=
        ((∑ j : Col a b,(d a b j:ℤ)*v j:ℤ):ℚ)/S := by
      simpa only [Int.cast_natCast] using divided_dot (fun j => (d a b j:ℤ)) v S
    have hrv : (∑ j : Col a b,(d a b j:ℚ)*r j*((v j:ℚ)/S))=
        ((∑ j : Col a b,R j*v j:ℤ):ℚ)/(S:ℚ)^2 := by
      rw [Int.cast_sum,sum_div]
      apply sum_congr rfl
      intro j _
      dsimp only [r]
      rw [Int.cast_mul]
      field_simp [ne_of_gt (hd j)]
    rw [huv,hrv]
    apply scalar_integer γ (S:ℚ) (2*ce:ℚ) _ _ _ hγ hSq
    dsimp only [γ]
    exact_mod_cast hcert

#print axioms integral_certificate
end Strichartz.Med.Resolvent33
