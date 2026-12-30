module

public import Strichartz.SpectralNextColumns
import all Strichartz.SpectralNextColumns

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A finite coefficient formula for each actual Gaussian Hermite entry. -/
noncomputable section
open Finset MeasureTheory Real Polynomial Filter
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext

theorem quadratic_hasSum (b z : ℂ) :
    HasSum (fun n : ℕ => z^n*quadCoeff b n) (Complex.exp (b*z^2)) := by
  have hi : Function.Injective (fun j : ℕ => 2*j) := by intro i j h; dsimp only at h; omega
  apply (hi.hasSum_iff (f:=fun n => z^n*quadCoeff b n) ?_).mp
  · have hs := NormedSpace.expSeries_div_hasSum_exp (b*z^2)
    rw [← Complex.exp_eq_exp_ℂ] at hs
    refine hs.congr_fun fun j => ?_
    rw [Function.comp_apply,quad_even,mul_pow,pow_mul]
    ring
  · intro n hn
    have h : n%2≠0 := fun h => hn ⟨n/2,by dsimp only; omega⟩
    simp [quadCoeff,h]

def columnCoefficient (q b : ℂ) (n m : ℕ) : ℂ :=
  ∑ i ∈ range (n+1),if i≤m then
    q^i/(i.factorial:ℂ)*quadCoeff b (n-i)*quadCoeff b (m-i) else 0

theorem shifted_quadratic_hasSum (A b z : ℂ) (i : ℕ) :
    HasSum (fun m : ℕ => z^m*(if i≤m then A*quadCoeff b (m-i) else 0))
      (A*z^i*Complex.exp (b*z^2)) := by
  have hi : Function.Injective (fun j : ℕ => j+i) := by intro j k h; dsimp only at h; omega
  apply (hi.hasSum_iff (f:=fun m => z^m*(if i≤m then A*quadCoeff b (m-i) else 0)) ?_).mp
  · have hs := (quadratic_hasSum b z).mul_left (A*z^i)
    refine hs.congr_fun fun j => ?_
    simp only [Function.comp_apply,show i≤j+i by omega,if_true,Nat.add_sub_cancel,pow_add]
    ring
  · intro m hm
    have h : ¬i≤m := fun h => hm ⟨m-i,by dsimp only; omega⟩
    simp [h]

theorem column_hasSum (q b z : ℂ) (n : ℕ) :
    HasSum (fun m : ℕ => z^m*columnCoefficient q b n m)
      (Complex.exp (b*z^2)*tracePoly (q*z) b n) := by
  have hs := hasSum_sum (s:=range (n+1)) fun i _ =>
    shifted_quadratic_hasSum (q^i/(i.factorial:ℂ)*quadCoeff b (n-i)) b z i
  have hv : (∑ i ∈ range (n+1),
      (q^i/(i.factorial:ℂ)*quadCoeff b (n-i))*z^i*Complex.exp (b*z^2)) =
        Complex.exp (b*z^2)*tracePoly (q*z) b n := by
    rw [tracePoly,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_pow]
    ring
  rw [hv] at hs
  refine hs.congr_fun fun m => ?_
  rw [columnCoefficient,Finset.mul_sum]

theorem column_series (C q b : ℂ) (n : ℕ) :
    HasFPowerSeriesAt (fun z : ℂ => C*Complex.exp (b*z^2)*tracePoly (q*z) b n)
      (FormalMultilinearSeries.ofScalars ℂ (fun m => C*columnCoefficient q b n m)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  refine Eventually.of_forall fun z => ?_
  rw [zero_add]
  rw [mul_assoc]
  refine ((column_hasSum q b z n).mul_left C).congr_fun fun m => ?_
  rw [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul]
  ring

theorem gaussian_matrix_coefficients (n m : ℕ) :
    polynomialMatrix X n m/((↑√(n.factorial:ℝ):ℂ)*(↑√(m.factorial:ℝ):ℂ)) =
      polynomialMatrix X 0 0*columnCoefficient (3/5) (-(1/5)) n m := by
  let L : LineH →L[ℂ] ℂ :=
    ((↑√(n.factorial:ℝ):ℂ)⁻¹) • ((innerSL ℂ (standard n)).comp (polynomialAct X))
  have hs := gen_scalar_series (a:=1) (by norm_num) L 1
  have ht := column_series (polynomialMatrix X 0 0) (3/5) (-(1/5)) n
  have he := hs.eq_formalMultilinearSeries_of_eventually ht (Eventually.of_forall fun z => by
    change (↑√(n.factorial:ℝ):ℂ)⁻¹*⟪standard n,polynomialAct X (coherent (1*z))⟫_ℂ=_
    rw [one_mul,mul_comm,← div_eq_mul_inv,coherent_column_right])
  have hc := congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff m) he
  simp only [FormalMultilinearSeries.coeff_ofScalars,one_pow,one_mul,L,
    _root_.smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
    smul_eq_mul] at hc
  change (↑√(n.factorial:ℝ):ℂ)⁻¹*⟪standard n,polynomialAct X (standard m)⟫_ℂ/
    (↑√(m.factorial:ℝ):ℂ)=_ at hc
  rw [polynomial_act_entry] at hc
  convert hc using 1
  rw [div_mul_eq_div_mul_one_div,div_eq_mul_inv]
  ring

end Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
