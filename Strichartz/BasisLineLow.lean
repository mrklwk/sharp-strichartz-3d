module

public import Strichartz.BasisLine
import all Strichartz.BasisLine
public import Mathlib.Analysis.Analytic.IsolatedZeros
import all Mathlib.Analysis.Analytic.IsolatedZeros

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The first two Hermites from difference quotients of the generating
family. The quotients converge in Hilbert norm, in particular in L² for the
line family. No differentiability assumptions on the family are needed. -/
noncomputable section
open Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (g : ℂ → E) (hg : ∀ z w, ⟪g z,g w⟫_ℂ = Complex.exp (conj z * w))
  (ht : ∀ v, (∀ z, ⟪v,g z⟫_ℂ = 0) → v = 0)

def series : FormalMultilinearSeries ℂ ℂ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
    ((↑√(n.factorial:ℝ) : ℂ)⁻¹ • basis g hg ht n)

theorem series_coeff (n : ℕ) :
    (series g hg ht).coeff n = (↑√(n.factorial:ℝ) : ℂ)⁻¹ • basis g hg ht n := by
  simp [FormalMultilinearSeries.coeff,series]

theorem expansion (z : ℂ) :
    HasSum (fun n => z^n • (series g hg ht).coeff n) (g z) := by
  refine ((basis g hg ht).hasSum_repr (g z)).congr_fun fun n => ?_
  rw [series_coeff,HilbertBasis.repr_apply_apply,basis_apply,smul_smul,div_eq_mul_inv]

theorem analytic : HasFPowerSeriesAt g (series g hg ht) 0 := by
  rw [hasFPowerSeriesAt_iff]
  exact Eventually.of_forall fun z => by simpa only [zero_add] using expansion g hg ht z

theorem first :
    Tendsto (fun t : ℂ => t⁻¹ • (g t - g 0)) (𝓝[≠] 0) (𝓝 (basis g hg ht 1)) := by
  have h : HasDerivAt g ((series g hg ht).coeff 1) 0 := (analytic g hg ht).hasDerivAt
  simpa [series_coeff] using h.tendsto_slope_zero

theorem second :
    Tendsto (fun t : ℂ => (t^2)⁻¹ • (g t + g (-t) - (2:ℂ) • g 0)) (𝓝[≠] 0)
      (𝓝 ((↑√2 : ℂ) • basis g hg ht 2)) := by
  have h : HasDerivAt (dslope g 0) ((series g hg ht).fslope.coeff 1) 0 :=
    (analytic g hg ht).has_fpower_series_dslope_fslope.hasDerivAt
  have hneg : Tendsto (fun t : ℂ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h0 : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h0.neg
    · filter_upwards [self_mem_nhdsWithin] with t ht using neg_ne_zero.mpr ht
  have hs := h.tendsto_slope_zero.add (h.tendsto_slope_zero.comp hneg)
  have h₂ : (series g hg ht).fslope.coeff 1 + (series g hg ht).fslope.coeff 1 =
      (↑√2:ℂ) • basis g hg ht 2 := by
    rw [← two_smul ℂ,FormalMultilinearSeries.coeff_fslope,series_coeff,smul_smul]
    congr 1
    have hs : (↑√2 : ℂ)^2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hn : (↑√2 : ℂ) ≠ 0 := by exact_mod_cast (show √2 ≠ 0 by positivity)
    norm_num [Nat.factorial]
    field_simp
    exact hs.symm
  rw [h₂] at hs
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  simp only [Function.comp_apply,zero_add,dslope_of_ne g hn,
    dslope_of_ne g (neg_ne_zero.mpr hn),slope_def_module,sub_zero,inv_neg]
  match_scalars <;> ring

end Strichartz.Free.Gauss.Line.Fock.Basis
