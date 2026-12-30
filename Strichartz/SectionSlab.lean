module

public import Strichartz.SectionCut
import all Strichartz.SectionCut

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The L² mass on a slab from an orthogonal expansion -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.ProductL2
variable {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {R : Lp ℂ 2 (μ.prod ν)} {g : ι → Lp ℂ 2 μ} {v : ι → Lp ℂ 2 ν} {a : ι → ℝ}

theorem norm_sq_tensor_sum (hg : Orthonormal ℂ g) (v : ι → Lp ℂ 2 ν)
    (a : ι → ℝ) (s : Finset ι) :
    ‖∑ i ∈ s, (a i : ℂ) • tensor (g i) (v i)‖^2 = ∑ i ∈ s, a i^2 * ‖v i‖^2 := by
  have he (x : Lp ℂ 2 (μ.prod ν)) : ((‖x‖^2 : ℝ) : ℂ) = ⟪x,x⟫_ℂ := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
    rfl
  apply Complex.ofReal_injective
  rw [he,sum_inner,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [← he,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      norm_tensor,hg.norm_eq_one,one_mul,mul_pow,sq_abs]
  · intro j _ hji
    rw [inner_smul_left,inner_smul_right,inner_tensor,
      hg.2 hji.symm,zero_mul,mul_zero,mul_zero]

theorem section_energy_set (hg : Orthonormal ℂ g)
    (h : HasSum (fun i => (a i:ℂ) • tensor (g i) (v i)) R) (S : Set β) (hS : MeasurableSet S) :
    HasSum (fun i => ∫ y in S, a i^2 * ‖v i y‖^2 ∂ν) (∫ y in S, ∫ x, ‖R (x,y)‖^2 ∂μ ∂ν) := by
  have hs := (localize (μ.prod ν) (measurable_snd hS)).hasSum h
  have hsa : HasSum (fun i => (a i:ℂ) • tensor (g i) (localize ν hS (v i)))
      (localize (μ.prod ν) (measurable_snd hS) R) := by
    have eq (i : ι) := localize_tensor hS (g i) (v i)
    simp only [map_smul,eq] at hs
    exact hs
  have he : ‖localize (μ.prod ν) (measurable_snd hS) R‖^2 =
      ∫ y in S, ∫ x, ‖R (x,y)‖^2 ∂μ ∂ν := by
    have eq : (Prod.snd : α × β → β) ⁻¹' S = (Set.univ : Set α) ×ˢ S := by ext; simp
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp R).aestronglyMeasurable).mp (Lp.memLp R)
    have hr := hi.restrict (s := (Set.univ : Set α) ×ˢ S)
    rw [← Measure.prod_restrict,Measure.restrict_univ] at hr
    rw [localize_sq,eq,← Measure.prod_restrict,Measure.restrict_univ]
    exact integral_prod_symm _ hr
  unfold HasSum at hsa ⊢
  simpa only [norm_sq_tensor_sum hg,he,localize_sq,integral_const_mul] using hsa.norm.pow 2

end Strichartz.ProductL2
