module

public import Strichartz.ProductTotal
import all Strichartz.ProductTotal
public import Strichartz.PuritySwapTensor
import all Strichartz.PuritySwapTensor
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import all Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
import all Mathlib.Analysis.InnerProductSpace.l2Space

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Parseval frames on products of concrete L² spaces

First take auxiliary Hilbert bases. Their products are orthonormal and total.
Replacing either basis by a Parseval frame preserves the sum of squared
coefficients, by summing in that variable first. This allows zero vectors
as in the redundant sign at angular frequency zero.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Strichartz.ProductL2
variable {ι κ : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Tight (e : ι → E) : Prop := ∀ x : E, HasSum (fun i => ‖⟪x,e i⟫_ℂ‖^2) (‖x‖^2)

theorem basis_tight (b : HilbertBasis ι ℂ E) : Tight b := by
  intro x
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)
  rw [inner_self_eq_norm_sq_to_K] at h
  change HasSum _ ((↑‖x‖ ^ 2 : ℂ).re) at h
  rw [← Complex.ofReal_pow,Complex.ofReal_re] at h
  refine h.congr_fun fun i => ?_
  change _ = (⟪x,b i⟫_ℂ * ⟪b i,x⟫_ℂ).re
  rw [← inner_conj_symm (b i) x,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem Tight.ext_zero {e : ι → E} (he : Tight e) {x : E}
    (h : ∀ i, ⟪x,e i⟫_ℂ = 0) : x = 0 := by
  have hs := he x
  simp only [h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at hs
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hs.unique hasSum_zero))

theorem Tight.isometry {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {e : ι → E} (he : Tight e) (U : E ≃ₗᵢ[ℂ] D) : Tight (fun i => U (e i)) := by
  intro y
  obtain ⟨x,rfl⟩ := U.surjective y
  simpa only [U.inner_map_map,U.norm_map] using he x

theorem sum_prod_iff {f : ι × κ → ℝ} {g : ι → ℝ} {a : ℝ}
    (hf : 0 ≤ f) (hg : ∀ i, HasSum (fun j => f (i,j)) (g i)) :
    HasSum f a ↔ HasSum g a := by
  refine ⟨fun h => h.prod_fiberwise hg, fun h => ?_⟩
  have hs : Summable f := (summable_prod_of_nonneg hf).mpr
    ⟨fun i => (hg i).summable, h.summable.congr (fun i => (hg i).tsum_eq.symm)⟩
  exact (hs.hasSum.prod_fiberwise hg).unique h ▸ hs.hasSum

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

private def leftCoeff (q : Lp ℂ 2 (μ.prod ν)) (y : Lp ℂ 2 ν) : Lp ℂ 2 μ :=
  (((tensorMap μ ν).flip y).mkContinuous ‖y‖
    (fun x => (norm_tensor x y).trans_le (mul_comm _ _).le)).adjoint q

private def rightCoeff (q : Lp ℂ 2 (μ.prod ν)) (x : Lp ℂ 2 μ) : Lp ℂ 2 ν :=
  ((tensorMap μ ν x).mkContinuous ‖x‖ (fun y => (norm_tensor x y).le)).adjoint q

private theorem inner_leftCoeff (q : Lp ℂ 2 (μ.prod ν)) (x : Lp ℂ 2 μ) (y : Lp ℂ 2 ν) :
    ⟪leftCoeff q y,x⟫_ℂ = ⟪q,tensor x y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

private theorem inner_rightCoeff (q : Lp ℂ 2 (μ.prod ν)) (x : Lp ℂ 2 μ) (y : Lp ℂ 2 ν) :
    ⟪rightCoeff q x,y⟫_ℂ = ⟪q,tensor x y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem tensor_orthonormal {e : ι → Lp ℂ 2 μ} {v : κ → Lp ℂ 2 ν}
    (he : Orthonormal ℂ e) (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (fun k : ι × κ => tensor (e k.1) (v k.2)) := by
  constructor
  · intro k
    rw [norm_tensor,he.norm_eq_one,hv.norm_eq_one,one_mul]
  · intro i j hij
    rw [inner_tensor]
    by_cases h : i.1 = j.1
    · rw [hv.2 (show i.2 ≠ j.2 from fun h' => hij (Prod.ext h h')),mul_zero]
    · rw [he.2 h,zero_mul]

private theorem tensor_basis_tight (e : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (v : HilbertBasis κ ℂ (Lp ℂ 2 ν)) :
    Tight (fun k : ι × κ => tensor (e k.1) (v k.2)) := by
  have ho := tensor_orthonormal e.orthonormal v.orthonormal
  have hz : (Submodule.span ℂ (Set.range
      (fun k : ι × κ => tensor (e k.1) (v k.2))))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    apply tensor_ext_zero
    intro x y
    rw [inner_eq_zero_symm,← inner_leftCoeff]
    have hx : leftCoeff q y = 0 := by
      apply (basis_tight e).ext_zero
      intro i
      rw [inner_leftCoeff,← inner_rightCoeff]
      have hy : rightCoeff q (e i) = 0 := by
        apply (basis_tight v).ext_zero
        intro j
        rw [inner_rightCoeff,inner_eq_zero_symm]
        exact (Submodule.mem_orthogonal _ q).mp hq _ (Submodule.subset_span ⟨(i,j),rfl⟩)
      rw [hy,inner_zero_left]
    rw [hx,inner_zero_left]
  simpa only [HilbertBasis.coe_mkOfOrthogonalEqBot] using
    basis_tight (HilbertBasis.mkOfOrthogonalEqBot ho hz)

private theorem right_iff (e : ι → Lp ℂ 2 μ) {v : κ → Lp ℂ 2 ν} (hv : Tight v)
    (q : Lp ℂ 2 (μ.prod ν)) :
    HasSum (fun k : ι × κ => ‖⟪q,tensor (e k.1) (v k.2)⟫_ℂ‖^2) (‖q‖^2) ↔
      HasSum (fun i => ‖rightCoeff q (e i)‖^2) (‖q‖^2) := by
  apply sum_prod_iff (fun _ => sq_nonneg _)
  intro i
  simpa only [inner_rightCoeff] using hv (rightCoeff q (e i))

private theorem left_iff {e : ι → Lp ℂ 2 μ} (he : Tight e) (v : κ → Lp ℂ 2 ν)
    (q : Lp ℂ 2 (μ.prod ν)) :
    HasSum (fun k : ι × κ => ‖⟪q,tensor (e k.1) (v k.2)⟫_ℂ‖^2) (‖q‖^2) ↔
      HasSum (fun j => ‖leftCoeff q (v j)‖^2) (‖q‖^2) := by
  rw [← (Equiv.prodComm κ ι).hasSum_iff]
  apply sum_prod_iff (fun _ => sq_nonneg _)
  intro j
  simpa only [inner_leftCoeff,Function.comp_apply,Equiv.prodComm_apply,Prod.fst_swap,
    Prod.snd_swap] using he (leftCoeff q (v j))

theorem Tight.tensor_product {e : ι → Lp ℂ 2 μ} {v : κ → Lp ℂ 2 ν}
    (he : Tight e) (hv : Tight v) :
    Tight (fun k : ι × κ => tensor (e k.1) (v k.2)) := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  obtain ⟨_,c,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 ν)
  intro q
  exact (right_iff e hv q).mpr ((right_iff e (basis_tight c) q).mp
    ((left_iff he c q).mpr ((left_iff (basis_tight b) c q).mp (tensor_basis_tight b c q))))

end Strichartz.ProductL2
