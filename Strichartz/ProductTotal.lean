module

public import Strichartz.ProductL2
import all Strichartz.ProductL2
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import all Mathlib.MeasureTheory.Function.AEEqOfIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Density of the span of products

Test an orthogonal vector against finite rectangles. On a fixed rectangle
of finite measure the vanishing extends to every measurable subset by the
π-system theorem. A countable cover then suffices for the general case.
-/
noncomputable section
open MeasureTheory MeasurableSpace Set
open scoped InnerProductSpace ENNReal
namespace Strichartz.ProductL2
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

private theorem vanish {ρ : Measure (α × β)}
    {f : α × β → ℂ} (hi : Integrable f ρ)
    (hr : ∀ (s : Set α) (t : Set β), MeasurableSet s → MeasurableSet t →
      ∫ z in s ×ˢ t, f z ∂ρ = 0) (S : Set (α × β)) (hS : MeasurableSet S) :
    ∫ z in S, f z ∂ρ = 0 := by
  have hu : ∫ z, f z ∂ρ = 0 := by simpa using hr univ univ .univ .univ
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod (by simp)
    ?_ ?_ ?_ S hS
  · rintro - ⟨s,hs,t,ht,rfl⟩
    exact hr s t hs ht
  · intro s hs h
    rw [setIntegral_compl hs hi,hu,h,sub_zero]
  · intro t hd hm hh
    rw [integral_iUnion hm hd hi.integrableOn]
    simp [hh]

omit [SigmaFinite μ] in
theorem rectangle {f : Lp ℂ 2 (μ.prod ν)}
    (h : ∀ u v, ⟪tensor u v,f⟫_ℂ = 0)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμ : μ s ≠ ∞) (hν : ν t ≠ ∞) : ∫ z in s ×ˢ t, f z ∂μ.prod ν = 0 := by
  have hf : μ.prod ν (s ×ˢ t) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hμ hν
  have he : indicatorConstLp 2 (hs.prod ht) hf (1:ℂ) =
      tensor (indicatorConstLp 2 hs hμ 1) (indicatorConstLp 2 ht hν 1) := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs.prod ht) (hμs := hf) (c := (1:ℂ)),
      tensor_ae (indicatorConstLp 2 hs hμ 1) (indicatorConstLp 2 ht hν 1),
      Measure.quasiMeasurePreserving_fst.ae
        (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμ) (c := (1:ℂ))),
      Measure.quasiMeasurePreserving_snd.ae
        (indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hν) (c := (1:ℂ)))]
      with z hz he hx hy
    rw [hz,he,hx,hy]
    by_cases h₁ : z.1 ∈ s <;> by_cases h₂ : z.2 ∈ t <;> simp [indicator,h₁,h₂]
  exact (L2.inner_indicatorConstLp_one (hs.prod ht) hf f).symm.trans (by rw [he,h])

theorem tensor_ext_zero {f : Lp ℂ 2 (μ.prod ν)}
    (h : ∀ u v, ⟪tensor u v,f⟫_ℂ = 0) : f = 0 := by
  have aux (n m : ℕ) : ∀ᵐ z ∂μ.prod ν, z ∈ spanningSets μ n ×ˢ spanningSets ν m → f z = 0 := by
    have hs := measurableSet_spanningSets μ n
    have ht := measurableSet_spanningSets ν m
    have hμ := measure_spanningSets_lt_top μ n
    have hν := measure_spanningSets_lt_top ν m
    have hfin : μ.prod ν (spanningSets μ n ×ˢ spanningSets ν m) ≠ ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hμ.ne hν.ne
    let ρ := (μ.prod ν).restrict (spanningSets μ n ×ˢ spanningSets ν m)
    haveI : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hfin
    have hi : Integrable (⇑f) ρ := integrableOn_Lp_of_measure_ne_top f (by norm_num) hfin
    apply (ae_restrict_iff' (hs.prod ht)).mp
    apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (μ := ρ) (f := ⇑f)
      (fun _ _ _ => hi.integrableOn)
    intro S hS _
    apply vanish hi _ S hS
    intro s t hs' ht'
    unfold ρ
    rw [Measure.restrict_restrict (hs'.prod ht'),prod_inter_prod]
    exact rectangle h (hs'.inter hs) (ht'.inter ht)
      ((measure_mono inter_subset_right).trans_lt hμ).ne
      ((measure_mono inter_subset_right).trans_lt hν).ne
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (aux n),Lp.coeFn_zero ℂ 2 (μ.prod ν)]
    with z hz h0
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show z.1 ∈ ⋃ n, spanningSets μ n by simp)
  obtain ⟨m,hm⟩ := mem_iUnion.mp (show z.2 ∈ ⋃ m, spanningSets ν m by simp)
  exact (hz n m ⟨hn,hm⟩).trans h0.symm

theorem total (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] :
    (Submodule.span ℂ (Set.range (fun p : Lp ℂ 2 μ × Lp ℂ 2 ν => tensor p.1 p.2))).topologicalClosure = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  apply tensor_ext_zero
  intro u v
  exact (Submodule.mem_orthogonal _ f).mp hf _ (subset_closure (Submodule.subset_span ⟨(u,v),rfl⟩))

end Strichartz.ProductL2
