module

public import Strichartz.SpectralNextCoefficientProduct
import all Strichartz.SpectralNextCoefficientProduct
public import Strichartz.SpectralNextCoverSum
import all Strichartz.SpectralNextCoverSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact factorial normalization and linear coefficient expansion. -/
noncomputable section
open Finset MvPolynomial Real
open Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
open Strichartz.SpectralNextRadial
namespace Strichartz.SpectralNextIdentification

theorem gaussianBlock_C_mul (q : ℝ) (N : ℕ) (c : ℝ) (p : Poly) :
    gaussianBlock q N (C c*p)=C c*gaussianBlock q N p := by
  have hi (k : ℕ) : laplacian^[k] (C c*p)=C c*laplacian^[k] p := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply',ih,laplacian_C_mul]
  simp only [gaussianBlock,hi,mul_sum]
  apply sum_congr rfl
  intro k hk
  ring

theorem gaussianBlock_coeff_expand (q : ℝ) (N : ℕ) (p : Poly) (n : Fin 4 →₀ ℕ) :
    ((gaussianBlock q N p)).coeff n=
      ∑ m ∈ p.support,(p).coeff m*((gaussianBlock q N (monomial m 1))).coeff n := by
  conv_lhs => rw [p.as_sum]
  rw [gaussianBlock_sum,coeff_sum]
  apply sum_congr rfl
  intro m hm
  rw [show monomial m ((p).coeff m)=C ((p).coeff m)*monomial m 1 by
    rw [C_mul_monomial,mul_one],gaussianBlock_C_mul,coeff_C_mul]

theorem coefficient_normalization (n m : Index) (N : ℕ)
    (hcoeff : ((gaussianBlock (3/5) N (monomial (indexFS m) 1))).coeff (indexFS n)=
      factorialWeight (indexFS m)*contractionSum (3/5) (1/5) (indexFS n) (indexFS m)) :
    positiveFour n m=√(factorialWeight (indexFS n))/√(factorialWeight (indexFS m))*
      ((gaussianBlock (3/5) N (monomial (indexFS m) 1))).coeff (indexFS n) := by
  rw [hcoeff,positive_four_contractions]
  have hp := factorialWeight_pos (indexFS m)
  have hs := sqrt_pos.mpr hp
  have he := sq_sqrt hp.le
  field_simp
  rw [he]
  ring

end Strichartz.SpectralNextIdentification
