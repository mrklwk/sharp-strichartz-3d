module

public import Strichartz.SpectralNextKernel
import all Strichartz.SpectralNextKernel
public import Strichartz.BasisBeam
import all Strichartz.BasisBeam

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Extracting actual Hermite columns from the coherent Gaussian kernel. -/
noncomputable section
open MeasureTheory Real Polynomial Filter
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext

theorem polynomial_pair_swap (P : ℝ[X]) (f g : LineH) :
    conj ⟪f,polynomialAct P g⟫_ℂ=⟪g,polynomialAct P f⟫_ℂ := by
  rw [polynomial_inner_integral,polynomial_inner_integral]
  erw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem gaussian_ground_real : conj (polynomialMatrix X 0 0)=polynomialMatrix X 0 0 := by
  rw [← polynomial_act_entry]
  exact polynomial_pair_swap X (standard 0) (standard 0)

theorem coherent_column (z : ℂ) (n : ℕ) :
    ⟪coherent z,polynomialAct X (standard n)⟫_ℂ/(↑√(n.factorial:ℝ):ℂ)=
      (polynomialMatrix X 0 0*Complex.exp (-(1/5:ℂ)*(conj z)^2))*
        tracePoly ((3/5:ℂ)*conj z) (-(1/5:ℂ)) n := by
  let L : LineH →L[ℂ] ℂ := (innerSL ℂ (coherent z)).comp (polynomialAct X)
  have hs := gen_scalar_series (a:=1) (by norm_num) L 1
  have ht := trace_series (polynomialMatrix X 0 0*Complex.exp (-(1/5:ℂ)*(conj z)^2))
    ((3/5:ℂ)*conj z) (-(1/5:ℂ))
  have he := hs.eq_formalMultilinearSeries_of_eventually ht (Eventually.of_forall fun w => by
    change ⟪coherent z,polynomialAct X (coherent (1*w))⟫_ℂ=_
    rw [one_mul,coherent_gaussian_gram,mul_assoc,← Complex.exp_add]
    congr 2
    unfold kernelExponent
    ring)
  have hc := congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff n) he
  simpa only [standard,FormalMultilinearSeries.coeff_ofScalars,one_pow,one_mul,L,
    ContinuousLinearMap.comp_apply,innerSL_apply_apply] using hc

theorem coherent_column_right (z : ℂ) (n : ℕ) :
    ⟪standard n,polynomialAct X (coherent z)⟫_ℂ/(↑√(n.factorial:ℝ):ℂ)=
      (polynomialMatrix X 0 0*Complex.exp (-(1/5:ℂ)*z^2))*
        tracePoly ((3/5:ℂ)*z) (-(1/5:ℂ)) n := by
  have he := congrArg (conj : ℂ → ℂ) (coherent_column z n)
  simpa only [map_div₀,polynomial_pair_swap,Complex.conj_ofReal,map_mul,gaussian_ground_real,
    ← Complex.exp_conj,map_neg,map_pow,map_div₀,map_ofNat,starRingEnd_self_apply,
    tracePoly,quadCoeff,map_sum,apply_ite,map_zero,map_one,Complex.conj_natCast] using he

end Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
