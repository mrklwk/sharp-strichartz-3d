module

public import Strichartz.SpectralNextTwoCoverSum
import all Strichartz.SpectralNextTwoCoverSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact factorial normalization and linear coefficient expansion. -/
noncomputable section
open Finset MvPolynomial Real
open Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
open Strichartz.SpectralNextTwo
namespace Strichartz.SpectralNextIdentificationTwo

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

theorem gaussianBlock_coeff_expand (q : ℝ) (N : ℕ) (p : Poly) (n : Fin 2 →₀ ℕ) :
    ((gaussianBlock q N p)).coeff n=
      ∑ m ∈ p.support,(p).coeff m*((gaussianBlock q N (monomial m 1))).coeff n := by
  conv_lhs => rw [p.as_sum]
  rw [gaussianBlock_sum,coeff_sum]
  apply sum_congr rfl
  intro m hm
  rw [show monomial m ((p).coeff m)=C ((p).coeff m)*monomial m 1 by
    rw [C_mul_monomial,mul_one],gaussianBlock_C_mul,coeff_C_mul]

end Strichartz.SpectralNextIdentificationTwo
