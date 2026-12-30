module

public import Mathlib.Algebra.MvPolynomial.PDeriv
import all Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic
import all Mathlib.Tactic
public import Mathlib.Data.Nat.Choose.Basic
import all Mathlib.Data.Nat.Choose.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Explicit radial monomials in four-variable Bargmann coordinates.
The square-free monomial in each coordinate-parity class is harmonic.
Its radial powers are exact Laplacian lowering vectors. -/
noncomputable section
open Finset MvPolynomial
namespace Strichartz.SpectralNextRadial

abbrev Poly := MvPolynomial (Fin 4) ℝ
def radius : Poly := ∑ i : Fin 4,(X i)^2
def euler (p : Poly) : Poly := ∑ i : Fin 4,X i*pderiv i p
def laplacian (p : Poly) : Poly := ∑ i : Fin 4,pderiv i (pderiv i p)
def degree (e : Fin 4 →₀ ℕ) : ℕ := ∑ i : Fin 4,e i
def radial (a : ℕ) (e : Fin 4 →₀ ℕ) : Poly := radius^a*monomial e 1

theorem derivative_radius (i : Fin 4) : pderiv i radius=2*X i := by
  classical
  simp [radius,Pi.single_apply]

theorem euler_radius_mul (p : Poly) : euler (radius*p)=radius*euler p+2*radius*p := by
  simp only [euler,pderiv_mul,derivative_radius,mul_add,Finset.sum_add_distrib]
  have h₁ : (∑ i : Fin 4,X i*(2*X i*p))=2*radius*p := by
    unfold radius
    rw [Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    ring
  have h₂ : (∑ i : Fin 4,X i*(radius*pderiv i p))=
      radius*(∑ i : Fin 4,X i*pderiv i p) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [h₁,h₂,add_comm]

theorem laplacian_radius_mul (p : Poly) :
    laplacian (radius*p)=radius*laplacian p+4*euler p+8*p := by
  have h (i : Fin 4) : pderiv i (pderiv i (radius*p)) =
      2*p+4*(X i*pderiv i p)+radius*pderiv i (pderiv i p) := by
    have hc : pderiv i (2:Poly)=0 := by
      exact pderiv_C (i:=i) (a:=(2:ℝ))
    simp [derivative_radius,map_add,hc]
    ring
  simp only [laplacian,h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,euler]
  ring

theorem laplacian_C_mul (c : ℝ) (p : Poly) :
    laplacian (C c*p)=C c*laplacian p := by
  simp only [laplacian,pderiv_C_mul,Finset.mul_sum]

theorem euler_monomial (e : Fin 4 →₀ ℕ) :
    euler (monomial e 1)=(degree e:Poly)*monomial e 1 := by
  simp only [euler,X_mul_pderiv_monomial,nsmul_eq_mul,← Finset.sum_mul,degree,Nat.cast_sum]

theorem harmonic_squarefree (e : Fin 4 →₀ ℕ) (he : ∀ i,e i≤1) :
    laplacian (monomial e 1)=0 := by
  classical
  apply sum_eq_zero
  intro i hi
  rw [pderiv_monomial,pderiv_monomial]
  have h : e i=0 ∨ e i=1 := by have := he i; omega
  rcases h with h|h <;> simp [Finsupp.coe_tsub,h]

theorem radial_succ (a : ℕ) (e : Fin 4 →₀ ℕ) :
    radial (a+1) e=radius*radial a e := by
  simp only [radial,pow_succ]
  ring

theorem euler_radial (a : ℕ) (e : Fin 4 →₀ ℕ) :
    euler (radial a e)=(2*a+degree e:Poly)*radial a e := by
  induction a with
  | zero => simpa only [radial,pow_zero,one_mul,Nat.cast_zero,mul_zero,zero_add] using
      euler_monomial e
  | succ a ih =>
      rw [radial_succ,euler_radius_mul,ih]
      push_cast
      ring

theorem laplacian_radial_succ (a : ℕ) (e : Fin 4 →₀ ℕ) (he : ∀ i,e i≤1) :
    laplacian (radial (a+1) e)=
      (4*(a+1)*(a+degree e+2):Poly)*radial a e := by
  induction a with
  | zero =>
      rw [radial_succ,laplacian_radius_mul]
      have h₀ : radial 0 e=monomial e 1 := by simp [radial]
      rw [h₀,harmonic_squarefree e he,euler_monomial]
      push_cast
      ring
  | succ a ih =>
      rw [radial_succ,laplacian_radius_mul,ih,euler_radial,radial_succ]
      push_cast
      ring

theorem laplacian_radial_zero (e : Fin 4 →₀ ℕ) (he : ∀ i,e i≤1) :
    laplacian (radial 0 e)=0 := by
  simpa only [radial,pow_zero,one_mul] using harmonic_squarefree e he

theorem laplacian_zero : laplacian 0=0 := by simp [laplacian]

theorem iterated_radial (a k : ℕ) (e : Fin 4 →₀ ℕ) (he : ∀ i,e i≤1) (hk : k≤a) :
    laplacian^[k] (radial a e)=
      C ((4:ℝ)^k*(a.descFactorial k:ℝ)*((a+degree e+1).descFactorial k:ℝ))*radial (a-k) e := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply',ih (by omega),laplacian_C_mul]
      have hm : a-k=(a-(k+1))+1 := by omega
      rw [hm,laplacian_radial_succ _ e he]
      have h₁ : a-(k+1)+degree e+2=a+degree e+1-k := by omega
      have hc : ((a-k:ℕ):Poly)=((a-(k+1):ℕ):Poly)+1 := by exact_mod_cast hm
      have hd : ((a+degree e+1-k:ℕ):Poly)=((a-(k+1):ℕ):Poly)+(degree e:Poly)+2 := by
        exact_mod_cast h₁.symm
      simp only [Nat.descFactorial_succ,pow_succ,Nat.cast_mul,map_mul,map_pow,map_natCast,
        map_ofNat]
      rw [hc,hd]
      ring

theorem iterated_radial_excess (a k : ℕ) (e : Fin 4 →₀ ℕ)
    (he : ∀ i,e i≤1) (hk : a<k) : laplacian^[k] (radial a e)=0 := by
  induction k with
  | zero => omega
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : a=k
      · subst k
        rw [iterated_radial a a e he le_rfl,Nat.sub_self,laplacian_C_mul,
          laplacian_radial_zero e he,mul_zero]
      · rw [ih (by omega),laplacian_zero]

theorem squarefree_degree_le (e : Fin 4 →₀ ℕ) (he : ∀ i,e i≤1) : degree e≤4 := by
  calc
    degree e≤∑ _ : Fin 4,1 := sum_le_sum fun i _ => he i
    _ = 4 := by simp

end Strichartz.SpectralNextRadial
