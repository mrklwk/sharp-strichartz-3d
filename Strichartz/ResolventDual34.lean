module

public import Strichartz.ResolventInteger33
import all Strichartz.ResolventInteger33
public import Strichartz.KrawtchoukDual34
import all Strichartz.KrawtchoukDual34

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Two integer transforms and one scalar inequality suffice.  Binomial
self-duality cancels every column denominator exactly, so there is no
residual-envelope table and no componentwise rounding obligation. -/
noncomputable section
namespace Strichartz.Med.Resolvent34
open Finset Polynomial Free.Stability.Hermite
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33

theorem kZ_eq (n i r : ℕ) : Medium.kZ n i r = Strichartz.Krawtchouk34.K n i r := by
  apply Int.cast_injective (α:=ℝ)
  rw [Medium.kZ_cast]
  have he : Polynomial.map (Int.castRingHom ℝ) (Strichartz.Krawtchouk34.gen n i) =
      gen n i := by
    simp [Strichartz.Krawtchouk34.gen, gen]
  rw [K, Strichartz.Krawtchouk34.K, ← he, coeff_map]
  rfl

def reverse (a b : ℕ) (i : Points a b) (r : Col a b) : ℤ :=
  Medium.kZ a r i.1 * Medium.kZ b r i.2

theorem weighted_reverse (a b : ℕ) (i : Points a b) (r : Col a b) :
    (p a b i:ℤ)*f a b i r = (d a b r:ℤ)*reverse a b i r := by
  simp only [Strichartz.Med.Resolvent32.p, f, d, reverse, Nat.cast_mul, kZ_eq]
  simpa only [mul_assoc] using Strichartz.Krawtchouk34.weighted_product
    a b i.1 i.2 r (by omega) (by omega)

theorem backward (a b : ℕ) (c : Points a b → ℕ) (y : Points a b → ℤ)
    (T : Col a b → ℤ)
    (h : ∀ r, (∑ i : Points a b, (c i:ℤ)*reverse a b i r*y i)=T r) :
    ∀ r, (∑ i : Points a b, (p a b i:ℤ)*c i*f a b i r*y i)=(d a b r:ℤ)*T r := by
  intro r
  rw [← h r, mul_sum]
  apply sum_congr rfl
  intro i _
  calc
    _ = ((p a b i:ℤ)*f a b i r)*c i*y i := by ring
    _ = _ := by rw [weighted_reverse]; ring

def residual (a b M S : ℕ) (v T : Col a b → ℤ) (r : Col a b) : ℤ :=
  (S:ℤ) - (M:ℤ)*2^(a+b)*v r + T r

theorem certificate (a b M q ce S : ℕ)
    (full : ℕ → ℕ → ℕ) (c : Points a b → ℕ)
    (v T : Col a b → ℤ) (y : Points a b → ℤ)
    (hS : 0<S) (hc : ∀ i,c i≤q) (hq : q<M)
    (hsplit : ∀ i : Points a b,full i.1 i.2=c i+
      (if i=first a b then ce else 0)+(if i=last a b then ce else 0))
    (hforward : ∀ i,(∑ j : Col a b,f a b i j*v j)=y i)
    (hback : ∀ j,(∑ i : Points a b,(c i:ℤ)*reverse a b i j*y i)=T j)
    (hcert : (2*ce:ℤ)*(∑ j : Col a b,(d a b j:ℤ)*
      ((((M:ℤ)-q)*2^(a+b))*S*v j+
        (((M:ℤ)-q)*2^(a+b))*residual a b M S v T j*v j+
        residual a b M S v T j^2)) ≤ ((M:ℤ)-q)*2^(a+b)*S^2) :
    Medium.Contra a b M (fun i => full i.1 i.2) := by
  apply integral_certificate a b M q ce S full c v
    (fun j => (d a b j:ℤ)*T j)
    (fun j => (d a b j:ℤ)*residual a b M S v T j)
    (fun j => (d a b j:ℤ)*residual a b M S v T j^2)
    y hS hc hq hsplit hforward (backward a b c y T hback)
  · intro j
    unfold residual
    ring
  · intro j
    exact le_of_eq (by ring)
  · convert hcert using 1
    congr 1
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring

#print axioms weighted_reverse
#print axioms certificate
end Strichartz.Med.Resolvent34
