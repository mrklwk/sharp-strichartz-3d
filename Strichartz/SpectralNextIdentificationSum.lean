module

public import Strichartz.SpectralNextIdentificationReindex
import all Strichartz.SpectralNextIdentificationReindex
public import Strichartz.SpectralNextCoefficientScalar
import all Strichartz.SpectralNextCoefficientScalar
public import Strichartz.SpectralNextNormalization
import all Strichartz.SpectralNextNormalization

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact coefficient identification, with the finite reindexing and all
factorial normalizations checked by the kernel. -/
noncomputable section
open Finset MvPolynomial
namespace Strichartz.SpectralNextIdentification
open SpectralNextRadial
set_option maxHeartbeats 2000000

def splitTerm (q : ℝ) (N : ℕ) (n m : Fin 4 →₀ ℕ) (s : SplitIndex) : ℝ := by
  classical
  exact if splitValid n m s then
    blockCoeff q N s.1*(Nat.multinomial univ s.2.1:ℝ)*
      (Nat.multinomial univ s.2.2:ℝ)*ascWeight (n-shift s.2.1) s.2.2
    else 0

theorem canonicalCoefficient_split (q : ℝ) (N : ℕ) (n m : Fin 4 →₀ ℕ) :
    canonicalCoefficient q N n m=∑ s ∈ splitIndices N,splitTerm q N n m s := by
  classical
  unfold canonicalCoefficient splitIndices
  rw [Finset.sum_sigma]
  apply sum_congr rfl
  intro k hk
  rw [mul_sum,Finset.sum_product]
  apply sum_congr rfl
  intro u hu
  by_cases hn : shift u≤n
  · simp only [if_pos hn,mul_sum]
    apply sum_congr rfl
    intro v hv
    by_cases hm : m=n-shift u+shift v
    · simp only [splitTerm,splitValid,hn,hm,and_self,if_true,mul_one]
      ring
    · simp only [splitTerm,splitValid,hn,hm,and_false,if_false,mul_zero]
  · simp only [if_neg hn,mul_zero,splitTerm,splitValid,hn,false_and,if_false,sum_const_zero]

theorem splitTerm_nonzero_valid {q : ℝ} {N : ℕ} {n m : Fin 4 →₀ ℕ}
    {s : SplitIndex} (h : splitTerm q N n m s≠0) : splitValid n m s := by
  classical
  by_contra hn
  exact h (by simp [splitTerm,hn])

theorem splitTerm_eq_contraction {N : ℕ} {n m : Fin 4 →₀ ℕ} {s : SplitIndex}
    (hn : degree n=N) (hs : s ∈ splitIndices N) (hv : splitValid n m s) :
    splitTerm (3/5) N n m s=factorialWeight m*
      contractionTerm (3/5) (1/5) n m (residual n s) := by
  classical
  obtain ⟨hk,hu,hw⟩ := (mem_splitIndices N s).mp hs
  have hnu : n=(n-shift s.2.1)+shift s.2.1 :=
    (tsub_add_cancel_of_le hv.1).symm
  have hN : N=degree (n-shift s.2.1)+2*s.1 := by
    calc N=degree n := hn.symm
         _=degree ((n-shift s.2.1)+shift s.2.1) := congrArg degree hnu
         _=degree (n-shift s.2.1)+2*s.1 := by rw [degree_add,degree_shift,hu]
  have he := scalar_coefficient_bridge_three_fifths (n-shift s.2.1) s.2.1 s.2.2 s.1 hu hw
  rw [←hN,←hnu,←hv.2] at he
  unfold residual
  simpa only [splitTerm,if_pos hv] using he

theorem canonicalCoefficient_contractions {N : ℕ} {n m : Fin 4 →₀ ℕ}
    (hn : degree n=N) (hm : degree m=N) :
    canonicalCoefficient (3/5) N n m=
      factorialWeight m*contractionSum (3/5) (1/5) n m := by
  classical
  rw [canonicalCoefficient_split,contractionSum,mul_sum]
  apply Finset.sum_bij_ne_zero (fun s _ _ => residual n s)
  · intro s hs hsn
    apply (mem_contractionBox n _).mpr
    intro i
    exact (valid_residual_good (splitTerm_nonzero_valid hsn) i).1
  · intro s hs hsn t ht htn he
    exact split_residual_injective hs ht (splitTerm_nonzero_valid hsn)
      (splitTerm_nonzero_valid htn) he
  · intro r hr hrn
    have hrt : contractionTerm (3/5) (1/5) n m r≠0 := by
      intro hzero
      exact hrn (by rw [hzero,mul_zero])
    obtain ⟨s,hs,hsv,he⟩ := good_has_split hn hm (contraction_nonzero_good hr hrt)
    refine ⟨s,hs,?_,he⟩
    rw [splitTerm_eq_contraction hn hs hsv,he]
    exact hrn
  · intro s hs hsn
    exact splitTerm_eq_contraction hn hs (splitTerm_nonzero_valid hsn)

theorem coeff_gaussianBlock_contractions {N : ℕ} {n m : Fin 4 →₀ ℕ}
    (hn : degree n=N) (hm : degree m=N) :
    ((gaussianBlock (3/5) N (monomial m 1))).coeff n=
      factorialWeight m*contractionSum (3/5) (1/5) n m := by
  rw [coeff_gaussianBlock]
  exact canonicalCoefficient_contractions hn hm

theorem positiveFour_gaussianBlock (n m : Index) (N : ℕ)
    (hn : Free.Gauss.Line.Fock.Basis.SpectralNext.degree n=N)
    (hm : Free.Gauss.Line.Fock.Basis.SpectralNext.degree m=N) :
    Free.Gauss.Line.Fock.Basis.SpectralNext.positiveFour n m=
      Real.sqrt (factorialWeight (indexFS n))/Real.sqrt (factorialWeight (indexFS m))*
        ((gaussianBlock (3/5) N (monomial (indexFS m) 1))).coeff (indexFS n) := by
  apply coefficient_normalization
  apply coeff_gaussianBlock_contractions
  · exact (degree_indexFS n).trans hn
  · exact (degree_indexFS m).trans hm

end Strichartz.SpectralNextIdentification
