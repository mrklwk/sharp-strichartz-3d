module

public import Strichartz.TripleLine
import all Strichartz.TripleLine
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import all Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The normalized line coefficients are the conjugates of the Taylor
coefficients of the shifted coherent overlap. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.TripleBlock
open Strichartz.Free Gauss.Line.Fock

theorem line_generating {a : ℂ} (ha : 0 < a.re) (c : ℂ) (p : LineH) (z : ℂ) :
    HasSum (fun n => conj (lineCoeff (Basis.shifted ha c) p n) * z^n)
      ⟪p,Basis.shift ha c z⟫_ℂ := by
  have h (n : ℕ) : ⟪Basis.shifted ha c n,Basis.shift ha c z⟫_ℂ =
      z^n / (Real.sqrt n.factorial:ℂ) :=
    Basis.basis_apply _ _ _ z n
  refine ((Basis.shifted ha c).hasSum_inner_mul_inner p (Basis.shift ha c z)).congr_fun
    fun n => ?_
  rw [h n,lineCoeff,map_div₀,Complex.conj_ofReal,inner_conj_symm]
  ring

theorem line_derivatives {a : ℂ} (ha : 0 < a.re) (c : ℂ) (p : LineH) (n : ℕ) :
    iteratedDeriv n (fun z => ⟪p,Basis.shift ha c z⟫_ℂ) 0 =
      (n.factorial:ℂ) * conj (lineCoeff (Basis.shifted ha c) p n) := by
  let f := fun i => conj (lineCoeff (Basis.shifted ha c) p i)
  have hp : HasFPowerSeriesAt (fun z => ⟪p,Basis.shift ha c z⟫_ℂ)
      (FormalMultilinearSeries.ofScalars ℂ f) (0:ℂ) := by
    refine ⟨1, ?_, by norm_num, ?_⟩
    · have hc : Summable fun j => ‖f j‖ := by
        simpa [f] using (line_generating ha c p 1).summable.norm
      simpa using (FormalMultilinearSeries.ofScalars ℂ f).le_radius_of_summable (r := 1)
        (by simpa [FormalMultilinearSeries.ofScalars_norm] using hc)
    · intro y _
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq',smul_eq_mul,zero_add,f]
        using line_generating ha c p y
  obtain ⟨r,hr⟩ := hp
  rw [iteratedDeriv_eq_iteratedFDeriv,← hr.factorial_smul (1:ℂ) n]
  rw [nsmul_eq_mul]
  exact congrArg ((n.factorial:ℂ) * ·)
    (FormalMultilinearSeries.coeff_ofScalars (p:=f) (n:=n))

end Strichartz.TripleBlock
