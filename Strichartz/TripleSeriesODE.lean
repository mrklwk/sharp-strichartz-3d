module

public import Strichartz.TripleSeriesTaylor
import all Strichartz.TripleSeriesTaylor
public import Mathlib.Analysis.Complex.CauchyIntegral
import all Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import all Mathlib.Analysis.SpecialFunctions.ExpDeriv

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Differentiate the linear differential equation for a quadratic
exponential repeatedly, then evaluate it at the origin. -/
noncomputable section
namespace Strichartz.TripleBlock

theorem iterated_linear_ode (F : ℂ → ℂ) (U V : ℂ)
    (h : ∀ z, HasDerivAt F ((U+V*z)*F z) z) (i : ℕ) :
    iteratedDeriv (i+1) F =
      fun z => (U+V*z)*iteratedDeriv i F z + i*V*iteratedDeriv (i-1) F z := by
  have hF : Differentiable ℂ F := fun z => (h z).differentiableAt
  have hD (n : ℕ) (z : ℂ) : HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n+1) F z) z := by
    rw [iteratedDeriv_succ]
    exact (ContDiff.differentiable_iteratedDeriv' n hF.contDiff z).hasDerivAt
  induction i with
  | zero =>
    funext z
    simpa only [Nat.zero_add,iteratedDeriv_one,iteratedDeriv_zero,Nat.cast_zero,zero_mul,add_zero]
      using (h z).deriv
  | succ i ih =>
    funext z
    have d := ((((hasDerivAt_id' z).const_mul V).const_add U).mul (hD i z)).add
      ((hD (i-1) z).const_mul ((i:ℂ)*V))
    conv_lhs => rw [iteratedDeriv_succ,ih]
    refine d.deriv.trans ?_
    cases i <;> simp only [Nat.succ_sub_one,Nat.cast_succ,Nat.cast_zero] <;> ring

theorem iterated_exp_quadratic (C A B : ℂ) (i : ℕ) :
    let F (z : ℂ) := C * Complex.exp (A*z+B*z^2)
    iteratedDeriv (i+1) F 0 =
      A*iteratedDeriv i F 0 + i*(2*B)*iteratedDeriv (i-1) F 0 := by
  intro F
  have h (z : ℂ) : HasDerivAt F ((A+2*B*z)*F z) z := by
    have d := (hasDerivAt_id' z)
    have hd := ((d.const_mul A).add ((d.pow 2).const_mul B)).cexp.const_mul C
    unfold F
    convert hd using 1
    norm_num
    ring
  simp only [iterated_linear_ode F A (2*B) h i,mul_zero,add_zero]

end Strichartz.TripleBlock
