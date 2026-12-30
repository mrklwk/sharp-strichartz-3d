module

public import Strichartz.TripleBlockTransfer
import all Strichartz.TripleBlockTransfer

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Swapping adjacent variables of the nested polynomial ring.
The generators X+Y+Z and XY+YZ+ZX are fixed by either transposition.
Their symmetry gives coefficient identities even off the total degree. -/
open Polynomial Finset
namespace Strichartz.TripleBlock
noncomputable section

section Exchange
variable {R : Type*} [CommSemiring R]

/-- Interchange the two variables, leaving the coefficient ring fixed. -/
def exchange : Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
  eval₂RingHom (mapRingHom C) (C X)

theorem exchange_C (p : Polynomial R) : exchange (C p) = p.map C :=
  eval₂_C (mapRingHom C) (C X)

theorem exchange_X : exchange (R := R) X = C X :=
  eval₂_X (mapRingHom C) (C X)

theorem exchange_coeff (p : Polynomial (Polynomial R)) (i j : ℕ) :
    ((exchange p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add,coeff_add,coeff_add,hp,hq,coeff_add,coeff_add]
  | monomial k p =>
    rw [← C_mul_X_pow_eq_monomial,_root_.map_mul,exchange_C,_root_.map_pow,exchange_X,
      ← C_pow,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp

end Exchange

theorem exchange_basis (n k : ℕ) : exchange (basis n k) = basis n k := by
  unfold basis
  simp only [_root_.map_mul,_root_.map_add,_root_.map_pow,exchange_X,exchange_C,
    Polynomial.map_X,Polynomial.map_C]
  ring

theorem map_exchange_basis (n k : ℕ) :
    (basis n k).map exchange = basis n k := by
  unfold basis
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,
    Polynomial.map_C,_root_.map_mul,_root_.map_add,exchange_X,exchange_C]
  ring

theorem exchange_poly (n : ℕ) (z : Col n → ℂ) :
    exchange (poly n z) = poly n z := by
  unfold poly
  rw [_root_.map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [_root_.map_mul,exchange_basis,exchange_C,Polynomial.map_C]

theorem map_exchange_poly (n : ℕ) (z : Col n → ℂ) :
    (poly n z).map exchange = poly n z := by
  change (mapRingHom exchange) (poly n z) = poly n z
  unfold poly
  rw [_root_.map_sum]
  refine sum_congr rfl fun i _ => ?_
  change Polynomial.map exchange _ = _
  rw [Polynomial.map_mul,map_exchange_basis,Polynomial.map_C,exchange_C,Polynomial.map_C]

theorem entry_swap₁ (n : ℕ) (z : Col n → ℂ) (a b c : ℕ) :
    entry (poly n z) a b c = entry (poly n z) b a c := by
  have h := exchange_coeff (poly n z) a b
  rw [exchange_poly] at h
  rw [entry,entry,h]

theorem entry_swap₂ (n : ℕ) (z : Col n → ℂ) (a b c : ℕ) :
    entry (poly n z) a b c = entry (poly n z) a c b := by
  have h : exchange ((poly n z).coeff a) = (poly n z).coeff a := by
    rw [← coeff_map,map_exchange_poly]
  simpa only [entry,h] using exchange_coeff ((poly n z).coeff a) b c

theorem swap₁ (n : ℕ) (z : Col n → ℂ) (a b c : ℕ) (h : a+b+c=n) :
    mass (poly n z) a b c = mass (poly n z) b a c := by
  subst n
  rw [mass,mass,entry_swap₁,Nat.mul_comm a.factorial b.factorial]

theorem swap₂ (n : ℕ) (z : Col n → ℂ) (a b c : ℕ) (h : a+b+c=n) :
    mass (poly n z) a b c = mass (poly n z) a c b := by
  subst n
  rw [mass,mass,entry_swap₂,Nat.mul_right_comm a.factorial b.factorial c.factorial]

end
end Strichartz.TripleBlock
