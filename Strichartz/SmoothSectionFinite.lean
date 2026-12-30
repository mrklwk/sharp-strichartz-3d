module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Strichartz.ProductL2
import all Strichartz.ProductL2
public import Mathlib.Analysis.InnerProductSpace.Subspace
import all Mathlib.Analysis.InnerProductSpace.Subspace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A finite tensor inequality for a contracted orthonormal family

The contraction only acts in the integrated variable. No orthogonality is
required of the factors in the other variable.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.ProductL2
variable {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {g : ι → E} {A : E →L[ℂ] Lp ℂ 2 μ}

omit [SigmaFinite μ] in
private theorem norm_sq_integral (f : Lp ℂ 2 μ) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp

omit [SigmaFinite μ] in
private theorem sum_contraction (hg : Orthonormal ℂ g) (hA : ∀ x, ‖A x‖ ≤ ‖x‖)
    (c : ι → ℂ) (s : Finset ι) :
    ‖∑ i ∈ s, c i • A (g i)‖^2 ≤ ∑ i ∈ s, ‖c i‖^2 := by
  have h : ‖∑ i ∈ s, c i • g i‖^2 = ∑ i ∈ s, ‖c i‖^2 :=
    hg.orthogonalFamily.norm_sum c s
  rw [← h]
  have hi := pow_le_pow_left₀ (norm_nonneg _) (hA (∑ i ∈ s, c i • g i)) 2
  simpa only [map_sum,map_smul] using hi

omit [SigmaFinite μ] in
private theorem sum_ae (s : Finset ι) (u : ι → Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, u i) x = ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert a s ha h =>
    rw [Finset.sum_insert ha]
    filter_upwards [h,Lp.coeFn_add (u a) (∑ i ∈ s, u i)] with x hx he
    rw [he,Pi.add_apply,hx,Finset.sum_insert ha]

private theorem sum_section_rep (g : ι → Lp ℂ 2 μ) (v : ι → Lp ℂ 2 ν)
    (a : ι → ℝ) (s : Finset ι) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ,
      (∑ i ∈ s, (a i : ℂ) • tensor (g i) (v i)) (x,y) =
        (∑ i ∈ s, ((a i : ℂ)*v i y) • g i) x := by
  classical
  have p : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have h : ∀ᵐ z ∂μ.prod ν, (∑ i ∈ s, (a i : ℂ) • tensor (g i) (v i)) z =
      ∑ i ∈ s, (a i : ℂ)*(g i z.1 * v i z.2) := by
    have ht : ∀ᵐ z ∂μ.prod ν, ∀ i ∈ s, ((a i : ℂ) • tensor (g i) (v i)) z =
        (a i : ℂ)*(g i z.1 * v i z.2) := by
      apply (ae_ball_iff s.countable_toSet).mpr
      intro i _
      filter_upwards [Lp.coeFn_smul (a i : ℂ) (tensor (g i) (v i)),tensor_ae (g i) (v i)]
        with z hz hz'
      rw [hz,Pi.smul_apply,hz',smul_eq_mul]
    filter_upwards [sum_ae s (fun i => (a i : ℂ) • tensor (g i) (v i)),ht] with z hz ht'
    exact hz.trans (Finset.sum_congr rfl ht')
  filter_upwards [Measure.ae_ae_of_ae_prod (p.quasiMeasurePreserving.ae h)] with y hy
  have hx : ∀ᵐ x ∂μ, ∀ i ∈ s, (((a i : ℂ)*v i y) • g i) x = ((a i : ℂ)*v i y) * g i x := by
    apply (ae_ball_iff s.countable_toSet).mpr
    intro i _
    exact Lp.coeFn_smul _ _
  filter_upwards [hy,hx,sum_ae s (fun i => ((a i : ℂ)*v i y) • g i)] with x he he' hs
  refine he.trans (Eq.trans ?_ hs.symm)
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [he' i hi]
  change (a i : ℂ)*(g i x * v i y) = (a i : ℂ)*v i y*g i x
  ring

theorem norm_sq_tensor_sum_le (hg : Orthonormal ℂ g) (hA : ∀ x, ‖A x‖ ≤ ‖x‖)
    (v : ι → Lp ℂ 2 ν) (a : ι → ℝ) (s : Finset ι) :
    ‖∑ i ∈ s, (a i : ℂ) • tensor (A (g i)) (v i)‖^2 ≤ ∑ i ∈ s, a i^2 * ‖v i‖^2 := by
  let R := ∑ i ∈ s, (a i : ℂ) • tensor (A (g i)) (v i)
  have hr := (memLp_two_iff_integrable_sq_norm (Lp.memLp R).aestronglyMeasurable).mp (Lp.memLp R)
  have hv (i : ι) : Integrable (fun y => a i^2 * ‖v i y‖^2) ν :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (v i)).aestronglyMeasurable).mp (Lp.memLp (v i))).const_mul _
  rw [norm_sq_integral,integral_prod_symm _ hr]
  conv_rhs =>
    arg 2
    ext i
    rw [norm_sq_integral,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hv i)]
  apply integral_mono_ae hr.integral_prod_right (integrable_finsetSum s (fun i _ => hv i))
  filter_upwards [sum_section_rep (A ∘ g) v a s] with y hy
  have hi := sum_contraction hg hA (fun i => (a i : ℂ) * v i y) s
  rw [norm_sq_integral] at hi
  apply le_trans (le_of_eq (integral_congr_ae (hy.mono fun x h => congrArg (fun z : ℂ => ‖z‖^2) h)))
  simpa only [Function.comp_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hi

end Strichartz.ProductL2

end
/-! # Nonnegative series with summable integral bounds -/
noncomputable section
open MeasureTheory Filter
namespace Strichartz.Space
variable {ι Ω : Type} [Countable ι] [MeasurableSpace Ω] {ρ : Measure Ω}
    {F : ι → Ω → ℝ}

theorem section_series_integrable (hf : ∀ i, Integrable (F i) ρ)
    (hn : ∀ i z, 0 ≤ F i z) (hs : Summable (fun i => ∫ z, F i z ∂ρ)) :
    Integrable (fun z => ∑' i, F i z) ρ ∧
    HasSum (fun i => ∫ z, F i z ∂ρ) (∫ z, ∑' i, F i z ∂ρ) := by
  have ha : Summable (fun i => ∫ z, ‖F i z‖ ∂ρ) := by
    simpa only [Real.norm_of_nonneg (hn _ _)] using hs
  have he := hasSum_integral_of_summable_integral_norm hf ha
  refine ⟨?_,he⟩
  by_contra h
  rw [integral_undef h] at he
  have hz : ∀ᵐ z ∂ρ, ∀ i, F i z = 0 := by
    apply ae_all_iff.mpr
    intro i
    have hle := le_hasSum he i (fun j _ => integral_nonneg (hn j))
    exact (integral_eq_zero_iff_of_nonneg (hn i) (hf i)).mp
      (le_antisymm hle (integral_nonneg (hn i)))
  apply h
  apply (integrable_zero Ω ℝ ρ).congr
  filter_upwards [hz] with z hz'
  simp only [Pi.zero_apply,hz',tsum_zero]

theorem section_series_majorant {w b : ι → ℝ} {M : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, Integrable (F i) ρ)
    (hn : ∀ i z, 0 ≤ F i z) (hle : ∀ i, (∫ z, F i z ∂ρ) ≤ b i)
    (hs : HasSum (fun i => w i*b i) M) :
    Integrable (fun z => ∑' i, w i*F i z) ρ ∧
      (∫ z, ∑' i, w i*F i z ∂ρ) ≤ M := by
  let f := fun i z => w i * F i z
  have hi (i : ι) : Integrable (f i) ρ := (hf i).const_mul _
  have hp (i : ι) (z : Ω) : 0 ≤ f i z := mul_nonneg (hw i) (hn i z)
  have hb (i : ι) : (∫ z, f i z ∂ρ) ≤ w i * b i := by
    rw [show f i = fun z => w i * F i z from rfl,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hle i) (hw i)
  have ha := Summable.of_nonneg_of_le (fun i => integral_nonneg (hp i)) hb hs.summable
  obtain ⟨h₁,h₂⟩ := section_series_integrable hi hp ha
  exact ⟨h₁,hasSum_le hb h₂ hs⟩
end Strichartz.Space
