module

public import Strichartz.SpectralNextTwoPositive
import all Strichartz.SpectralNextTwoPositive

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! One nonnegative radial eigenvector through every Cartesian index.
Summing these vectors gives a strictly positive Schur weight on a
finite degree block, without a full spherical-harmonic decomposition. -/
noncomputable section
open Finset MvPolynomial
namespace Strichartz.SpectralNextTwo

theorem square_shift_coefficient_zero (p : Poly) (e n : Fin 2 →₀ ℕ)
    (hn : ¬∃ k : Fin 2 →₀ ℕ,n=2 • k+e) :
    ((squareVariables p*monomial e 1)).coeff n=0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
      rw [squareVariables_monomial,monomial_mul]
      have h : 2 • d+e≠n := fun h => hn ⟨d,h.symm⟩
      simp [coeff_monomial,h,Ne.symm h]
  | add p q hp hq => simp [map_add,add_mul,hp,hq]

theorem radial_coefficient_nonneg (a : ℕ) (e n : Fin 2 →₀ ℕ) :
    0≤((radial a e)).coeff n := by
  by_cases hn : ∃ k : Fin 2 →₀ ℕ,n=2 • k+e
  · obtain ⟨k,rfl⟩ := hn
    rw [radial_coefficient]
    split_ifs <;> positivity
  · have hz := square_shift_coefficient_zero ((∑ i : Fin 2,(X i:Poly))^a) e n hn
    rw [map_pow,expanded_radius] at hz
    exact le_of_eq hz.symm

def parity (m : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ := m.mapRange (fun n => n%2) (by decide)
def halves (m : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ := m.mapRange (fun n => n/2) (by decide)

theorem parity_le_one (m : Fin 2 →₀ ℕ) (i : Fin 2) : parity m i≤1 := by
  simp only [parity,Finsupp.mapRange_apply]
  omega

theorem parity_decomposition (m : Fin 2 →₀ ℕ) : m=2 • halves m+parity m := by
  ext i
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,halves,parity,Finsupp.mapRange_apply]
  omega

theorem parity_degree (m : Fin 2 →₀ ℕ) : degree m=2*degree (halves m)+degree (parity m) := by
  conv_lhs => rw [parity_decomposition m]
  simp only [degree,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]

def cover (m : Fin 2 →₀ ℕ) : Poly := radial (degree (halves m)) (parity m)

theorem cover_coefficient_nonneg (m n : Fin 2 →₀ ℕ) : 0≤((cover m)).coeff n :=
  radial_coefficient_nonneg _ _ _

theorem cover_coefficient_pos (m : Fin 2 →₀ ℕ) : 0<((cover m)).coeff m := by
  have h := radial_coefficient_pos (degree (halves m)) (parity m) (halves m) rfl
  rw [← parity_decomposition m] at h
  exact h

theorem cover_eigenvector (q : ℝ) (m : Fin 2 →₀ ℕ) :
    gaussianBlock q (degree m) (cover m)=
      C (radialValue q (degree (halves m)) (degree (parity m)))*cover m := by
  rw [parity_degree]
  exact gaussianBlock_radial q _ _ (parity_le_one m)

theorem cover_coefficient_bound (B : ℝ) (m n : Fin 2 →₀ ℕ)
    (hb : radialValue (3/5) (degree (halves m)) (degree (parity m))≤B) :
    ((gaussianBlock (3/5) (degree m) (cover m))).coeff n≤B*((cover m)).coeff n := by
  rw [cover_eigenvector,coeff_C_mul]
  exact mul_le_mul_of_nonneg_right hb (cover_coefficient_nonneg m n)

theorem cover_coefficient_five (m n : Fin 2 →₀ ℕ) (hm : 5≤degree m) :
    ((gaussianBlock (3/5) (degree m) (cover m))).coeff n≤(9/25:ℝ)*((cover m)).coeff n := by
  apply cover_coefficient_bound
  exact radialValue_five (by rw [←parity_degree]; exact hm)

theorem cover_coefficient_six (m n : Fin 2 →₀ ℕ) (hm : 6≤degree m) :
    ((gaussianBlock (3/5) (degree m) (cover m))).coeff n≤(161/500:ℝ)*((cover m)).coeff n := by
  apply cover_coefficient_bound
  exact radialValue_six (by rw [←parity_degree]; exact hm)

end Strichartz.SpectralNextTwo
