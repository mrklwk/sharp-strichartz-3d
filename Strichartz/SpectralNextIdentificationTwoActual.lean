module

public import Strichartz.SpectralNextIdentificationTwoSum
import all Strichartz.SpectralNextIdentificationTwoSum
public import Strichartz.GroundMeanLow29
import all Strichartz.GroundMeanLow29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual two-dimensional Gaussian-weighted Hermite matrix agrees
with the canonical polynomial block at every total degree. -/
noncomputable section
open MvPolynomial Real
open Strichartz.SpectralNextTwo
namespace Strichartz.SpectralNextIdentificationTwo

theorem actual_pair_gaussianBlock (n m : Index) (N : ℕ)
    (hn : pairDegree n=N) (hm : pairDegree m=N) :
    Free.Gauss.Line.Fock.Basis.SpectralNext.entry₂ Polynomial.X n m=
      (((3/5:ℝ)*(√(factorialWeight (indexFS n))/√(factorialWeight (indexFS m)))*
        ((gaussianBlock (3/5) N (monomial (indexFS m) 1))).coeff (indexFS n):ℝ):ℂ) := by
  rw [Free.Gauss.Line.Fock.Basis.SpectralNext.pair_equal_degree n m
    (show n.1+n.2=m.1+m.2 from hn.trans hm.symm)]
  change (((3/5:ℝ)*positivePair n m:ℝ):ℂ)=_
  rw [positivePair_gaussianBlock n m N hn hm,mul_assoc]

end Strichartz.SpectralNextIdentificationTwo
