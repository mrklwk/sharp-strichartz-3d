module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import all Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Strichartz.PolarDefs
import all Strichartz.PolarDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Spacetime isometry for a measurable family of angular isometries -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Strichartz.Free

variable {A Θ X : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [MeasurableSpace Θ] [MeasurableSpace X]
  {τ : Measure Θ} {μ : Measure X} [IsProbabilityMeasure τ] [SFinite μ]
  {u : A → Θ × X → ℂ}

theorem spacetime_isometry (hm : ∀ a, Measurable (u a))
    (hs : ∀ᵐ θ ∂τ, ∃ L : A →ₗᵢ[ℂ] Lp ℂ 2 μ, ∀ a, ⇑(L a) =ᵐ[μ] fun x => u a (θ,x)) :
    ∃ T : A →ₗᵢ[ℂ] Lp ℂ 2 (τ.prod μ), ∀ a, ⇑(T a) =ᵐ[τ.prod μ] u a := by
  have ht (a : A) : ∀ᵐ θ ∂τ,
      Integrable (fun x => ‖u a (θ,x)‖^2) μ ∧ (∫ x, ‖u a (θ,x)‖^2 ∂μ) = ‖a‖^2 := by
    filter_upwards [hs] with θ h
    obtain ⟨L,hL⟩ := h
    have eq : (fun x => ‖L a x‖^2) =ᵐ[μ] fun x => ‖u a (θ,x)‖^2 := by
      filter_upwards [hL a] with x hx
      rw [hx]
    have hnorm := real_inner_self_eq_norm_sq (L a)
    rw [L2.inner_def,L.norm_map] at hnorm
    simp_rw [real_inner_self_eq_norm_sq] at hnorm
    exact ⟨((memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp (L a))).congr eq,
      (integral_congr_ae eq).symm.trans hnorm⟩
  have hi (a : A) : Integrable (fun z => ‖u a z‖^2) (τ.prod μ) := by
    refine (integrable_prod_iff ((hm a).norm.pow_const (2:ℕ)).aestronglyMeasurable).mpr
      ⟨(ht a).mono (fun _ h => h.1),?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (integrable_const (‖a‖^2)).congr ((ht a).mono fun _ h => h.2.symm)
  have hh (a : A) : MemLp (u a) 2 (τ.prod μ) :=
    (memLp_two_iff_integrable_sq_norm (hm a).aestronglyMeasurable).mpr (hi a)
  let T := fun a => (hh a).toLp (u a)
  have he (a : A) : ⇑(T a) =ᵐ[τ.prod μ] u a := (hh a).coeFn_toLp
  have hadd (a b : A) : T (a+b) = T a + T b := by
    have eq : u (a+b) =ᵐ[τ.prod μ] u a + u b := by
      apply (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun (hm _) ((hm _).add (hm _)))).mpr
      filter_upwards [hs] with θ h
      obtain ⟨L,hL⟩ := h
      filter_upwards [hL (a+b),hL a,hL b,Lp.coeFn_add (L a) (L b)] with x hx ha hb hab
      rw [← hx,map_add,hab,Pi.add_apply,ha,hb]
      rfl
    apply Lp.ext
    filter_upwards [he (a+b),he a,he b,Lp.coeFn_add (T a) (T b),eq] with z hz ha hb hab heq
    rw [hz,hab,heq,Pi.add_apply,Pi.add_apply,ha,hb]
  have hsmul (c : ℂ) (a : A) : T (c • a) = c • T a := by
    have eq : u (c • a) =ᵐ[τ.prod μ] c • u a := by
      have hcm : Measurable (c • u a) := (measurable_const (a := c)).smul (hm a)
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm _) hcm)).mpr
      filter_upwards [hs] with θ h
      obtain ⟨L,hL⟩ := h
      filter_upwards [hL (c • a),hL a,Lp.coeFn_smul c (L a)] with x hx ha hca
      rw [← hx,map_smul,hca]
      simp only [Pi.smul_apply,ha]
    apply Lp.ext
    filter_upwards [he (c • a),he a,Lp.coeFn_smul c (T a),eq] with z hz ha hca heq
    rw [hz,hca,heq,Pi.smul_apply,Pi.smul_apply,ha]
  have hnorm (a : A) : ‖T a‖ = ‖a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    calc
      _ = ∫ z, ‖u a z‖^2 ∂τ.prod μ := by
        apply integral_congr_ae
        filter_upwards [he a] with z hz
        rw [hz]
      _ = ∫ _ : Θ, ‖a‖^2 ∂τ := (integral_prod _ (hi a)).trans
        (integral_congr_ae ((ht a).mono fun _ h => h.2))
      _ = _ := by simp
  exact ⟨⟨⟨⟨T,hadd⟩,hsmul⟩,hnorm⟩,he⟩

omit [IsProbabilityMeasure τ] [SFinite μ] in
theorem spacetime_subseq
    (hu : ∃ T : A →ₗᵢ[ℂ] Lp ℂ 2 (τ.prod μ), ∀ a, ⇑(T a) =ᵐ[τ.prod μ] u a)
    {g : ℕ → A} {p : A} (h : Tendsto g atTop (𝓝 p)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂τ.prod μ,
      Tendsto (fun n => u (g (φ n)) z) atTop (𝓝 (u p z)) := by
  obtain ⟨T,hT⟩ := hu
  have ht : Tendsto (fun n => T (g n)) atTop (𝓝 (T p)) := (T.continuous.tendsto _).comp h
  obtain ⟨φ,hφ,h'⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  filter_upwards [h',hT p,ae_all_iff.mpr fun n => hT (g (φ n))] with z hz hp he
  rw [← hp]
  exact hz.congr' (Eventually.of_forall he)

end Strichartz.Free
