module

public import Strichartz.BasisLineGraph
import all Strichartz.BasisLineGraph
public import Strichartz.BasisLineGram
import all Strichartz.BasisLineGram
public import Mathlib.Analysis.Analytic.OfScalars
import all Mathlib.Analysis.Analytic.OfScalars

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exponential kernel has feature vectors (z^n / √(n!)) in ℓ².
They are total by uniqueness of scalar power series. -/
noncomputable section
open Real
open scoped InnerProductSpace ComplexConjugate lp
namespace Strichartz.Free.Gauss.Line.Fock.Basis

def powers (z : ℂ) : ℓ²(ℕ, ℂ) := by
  refine ⟨fun n => z^n / (↑√(n.factorial:ℝ) : ℂ), ?_⟩
  apply (memℓp_gen_iff (p := 2) (by norm_num)).mpr
  refine (NormedSpace.expSeries_div_hasSum_exp (‖z‖^2)).summable.congr fun n => ?_
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),div_pow,sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem powers_apply (z : ℂ) (n : ℕ) :
    powers z n = z^n / (↑√(n.factorial:ℝ) : ℂ) := rfl

theorem powers_gram (z w : ℂ) :
    ⟪powers z,powers w⟫_ℂ = Complex.exp (conj z * w) := by
  rw [Complex.exp_eq_exp_ℂ]
  apply (lp.hasSum_inner (𝕜 := ℂ) (powers z) (powers w)).unique
  refine (NormedSpace.expSeries_div_hasSum_exp (conj z * w)).congr_fun fun n => ?_
  rw [powers_apply,powers_apply,RCLike.inner_apply',map_div₀,map_pow,Complex.conj_ofReal,
    div_mul_div_comm,← sq,← Complex.ofReal_pow,sq_sqrt (Nat.cast_nonneg _),mul_pow,
    Complex.ofReal_natCast]

theorem powers_total (v : ℓ²(ℕ, ℂ)) (hv : ∀ z, ⟪v,powers z⟫_ℂ = 0) : v = 0 := by
  let c := fun n : ℕ => conj (v n) / (↑√(n.factorial:ℝ) : ℂ)
  have hs (z : ℂ) : HasSum (fun n => c n * z^n) 0 := by
    rw [← hv z]
    refine (lp.hasSum_inner (𝕜 := ℂ) v (powers z)).congr_fun fun n => ?_
    rw [powers_apply,RCLike.inner_apply']
    unfold c
    ring
  have hp : HasFPowerSeriesAt 0 (FormalMultilinearSeries.ofScalars ℂ c) (0:ℂ) := by
    refine ⟨1, ?_, by norm_num, ?_⟩
    · have hc : Summable fun n => ‖c n‖ := by simpa using (hs 1).summable.norm
      simpa using (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable (r := 1)
        (by simpa [FormalMultilinearSeries.ofScalars_norm] using hc)
    · intro y _
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq',smul_eq_mul,Pi.zero_apply]
        using hs y
  apply lp.ext
  funext n
  have hc : c n = 0 := (FormalMultilinearSeries.ofScalars_eq_zero ℂ n).mp
    (congrFun hp.eq_zero n)
  have hn : (↑√(n.factorial:ℝ) : ℂ) ≠ 0 := by
    have h := Nat.factorial_pos n
    exact_mod_cast (Real.sqrt_pos.mpr (show (0:ℝ) < n.factorial by exact_mod_cast h)).ne'
  change v n = 0
  simpa [c,hn] using hc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (g : ℂ → E) (hg : ∀ z w, ⟪g z,g w⟫_ℂ = Complex.exp (conj z * w))
  (ht : ∀ v, (∀ z, ⟪v,g z⟫_ℂ = 0) → v = 0)

def repr : E →ₗᵢ[ℂ] ℓ²(ℕ, ℂ) :=
  (isometry_of_gram g powers (fun z w => (hg z w).trans (powers_gram z w).symm) ht).choose

theorem repr_eq (z : ℂ) : repr g hg ht (g z) = powers z :=
  (isometry_of_gram g powers (fun z w => (hg z w).trans (powers_gram z w).symm) ht).choose_spec z

theorem repr_apply (z : ℂ) (n : ℕ) :
    repr g hg ht (g z) n = z^n / (↑√(n.factorial:ℝ) : ℂ) := by
  rw [repr_eq,powers_apply]

theorem repr_onto : Function.Surjective (repr g hg ht) :=
  onto_of_total powers powers_total (repr g hg ht) fun z => ⟨g z,repr_eq g hg ht z⟩

def basis : HilbertBasis ℕ ℂ E :=
  ⟨LinearIsometryEquiv.ofSurjective (repr g hg ht) (repr_onto g hg ht)⟩

theorem basis_apply (z : ℂ) (n : ℕ) :
    ⟪basis g hg ht n,g z⟫_ℂ = z^n / (↑√(n.factorial:ℝ) : ℂ) := by
  rw [← HilbertBasis.repr_apply_apply]
  exact repr_apply g hg ht z n

end Strichartz.Free.Gauss.Line.Fock.Basis
