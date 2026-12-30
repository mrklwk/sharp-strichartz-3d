module

public import Strichartz.SpectralNextIdentificationTwoProduct
import all Strichartz.SpectralNextIdentificationTwoProduct

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Finset MvPolynomial Real
open Strichartz.SpectralNextTwo
namespace Strichartz.SpectralNextIdentificationTwo

theorem coefficient_normalization (n m : Index) (N : ℕ)
    (hcoeff : ((gaussianBlock (3/5) N (monomial (indexFS m) 1))).coeff (indexFS n)=
      factorialWeight (indexFS m)*contractionSum (3/5) (1/5) (indexFS n) (indexFS m)) :
    positivePair n m=√(factorialWeight (indexFS n))/√(factorialWeight (indexFS m))*
      ((gaussianBlock (3/5) N (monomial (indexFS m) 1))).coeff (indexFS n) := by
  rw [hcoeff,positive_pair_contractions]
  have hp := factorialWeight_pos (indexFS m)
  have hs := sqrt_pos.mpr hp
  have he := sq_sqrt hp.le
  field_simp
  rw [he]
  ring

end Strichartz.SpectralNextIdentificationTwo
