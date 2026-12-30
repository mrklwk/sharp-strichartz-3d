module

public import Strichartz.PuritySwapMap
import all Strichartz.PuritySwapMap
public import Strichartz.PuritySwapTensor
import all Strichartz.PuritySwapTensor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The purity equals the fourth moment of the singular values

Compute the exchange inner product first for a finite sum. Orthogonality
in both coordinates eliminates every off-diagonal term. Joint continuity
gives the formula for any norm-convergent orthogonal expansion.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.ProductL2
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {ι : Type} {f : Lp ℂ 2 (μ.prod ν)}
    {e : ι → Lp ℂ 2 μ} {v : ι → Lp ℂ 2 ν} {a : ι → ℝ}

private theorem coeff_inner [DecidableEq ι] (he : Orthonormal ℂ e) (hv : Orthonormal ℂ v)
    (a : ι → ℝ) (s : Finset ι) (i j : ι) (hi : i ∈ s) :
    ⟪∑ k ∈ s, (a k:ℂ) • tensor (e k) (v k), tensor (e i) (v j)⟫_ℂ =
      if i = j then (a i:ℂ) else 0 := by
  rw [sum_inner,Finset.sum_eq_single_of_mem i hi]
  · rw [inner_smul_left,inner_tensor,Complex.conj_ofReal,
      orthonormal_iff_ite.mp he,orthonormal_iff_ite.mp hv]
    by_cases h : i = j <;> simp [h]
  · intro k _ hk
    rw [inner_smul_left,inner_tensor,he.2 hk,zero_mul,mul_zero]

theorem purity_finite (he : Orthonormal ℂ e) (hv : Orthonormal ℂ v)
    (a : ι → ℝ) (s : Finset ι) :
    purity (∑ i ∈ s, (a i:ℂ) • tensor (e i) (v i)) = ∑ i ∈ s, a i ^ 4 := by
  classical
  let g := ∑ i ∈ s, (a i:ℂ) • tensor (e i) (v i)
  have hswap : swap (tensor g g) = ∑ i ∈ s, ∑ j ∈ s,
      ((a i:ℂ)*(a j:ℂ)) • tensor (tensor (e i) (v j)) (tensor (e j) (v i)) := by
    unfold g swap
    rw [tensor_sum]
    simp only [map_sum,map_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun z => ((a i:ℂ)*(a j:ℂ)) • z) (swap_tensor (e i) (e j) (v i) (v j))
  have hmain : ⟪tensor g g, swap (tensor g g)⟫_ℂ = ∑ i ∈ s, (a i:ℂ)^4 := by
    rw [hswap,inner_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
    · rw [inner_smul_right,inner_tensor]
      change (a i:ℂ) * a i * (⟪g,tensor (e i) (v i)⟫_ℂ * ⟪g,tensor (e i) (v i)⟫_ℂ) = _
      unfold g
      rw [coeff_inner he hv a s i i hi,if_pos rfl]
      ring
    · intro j _ hj
      rw [inner_smul_right,inner_tensor]
      unfold g
      rw [coeff_inner he hv a s i j hi,if_neg (Ne.symm hj),zero_mul,mul_zero]
  change (⟪tensor g g,swap (tensor g g)⟫_ℂ).re = _
  rw [hmain,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem purity_sum (he : Orthonormal ℂ e) (hv : Orthonormal ℂ v)
    (hs : HasSum (fun i => (a i:ℂ) • tensor (e i) (v i)) f) :
    HasSum (fun i => (a i)^4) (purity f) := by
  unfold HasSum at hs ⊢
  simpa only [Function.comp_def,purity_finite he hv a] using
    ((continuous_purity μ ν).tendsto f).comp hs

end Strichartz.ProductL2
