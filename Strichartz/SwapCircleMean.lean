module

public import Strichartz.FreeGroup
import all Strichartz.FreeGroup
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import all Mathlib.Analysis.InnerProductSpace.Projection.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Averaging measure preserving maps on L²

The pointwise scalar integral represents the weak average. We prove
square integrability before interchanging the angle and spatial integrals.
-/
noncomputable section
open MeasureTheory Function
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.OrbitMean
variable {Θ X : Type} [MeasurableSpace Θ] [MeasurableSpace X]
  {ν : Measure Θ} [IsProbabilityMeasure ν] {μ : Measure X} [SigmaFinite μ]

theorem norm_sq {v : Θ → ℂ} (hi : Integrable (fun θ => ‖v θ‖^2) ν) :
    ‖∫ θ, v θ ∂ν‖^2 ≤ ∫ θ, ‖v θ‖^2 ∂ν := by
  by_cases hv : Integrable v ν
  · let m := ∫ θ, ‖v θ‖ ∂ν
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm v) 2).trans ?_
    have ha := hv.norm.const_mul (2*m)
    have hb : Integrable (fun _ : Θ => m^2) ν := integrable_const _
    have hs : Integrable (fun θ => ‖v θ‖^2 - 2*m*‖v θ‖) ν := hi.sub ha
    have h : 0 ≤ ∫ θ, ‖v θ‖^2 - 2*m*‖v θ‖ + m^2 ∂ν :=
      integral_nonneg fun θ => by
        change 0 ≤ ‖v θ‖^2 - 2*m*‖v θ‖ + m^2
        linarith only [sq_nonneg (‖v θ‖-m)]
    rw [integral_add hs hb, integral_sub hi ha, integral_const_mul] at h
    simp only [integral_const,probReal_univ,one_smul] at h
    change m^2 ≤ _
    change 0 ≤ _ - 2*m*m + m^2 at h
    linarith only [h]
  · rw [integral_undef hv,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact integral_nonneg fun _ => sq_nonneg _

variable {R : Θ → X → X}

theorem preserving (hm : Measurable (uncurry R)) (hp : ∀ θ, MeasurePreserving (R θ) μ μ) :
    MeasurePreserving (uncurry R) (ν.prod μ) μ :=
  measurePreserving_snd.comp ((MeasurePreserving.id ν).skew_product hm
    (ae_of_all _ fun θ => (hp θ).map_eq))

theorem mem (hm : Measurable (uncurry R)) (hp : ∀ θ, MeasurePreserving (R θ) μ μ)
    (ν : Measure Θ) [IsProbabilityMeasure ν] (g : Lp ℂ 2 μ) :
    MemLp (fun x => ∫ θ, g (R θ x) ∂ν) 2 μ := by
  have h := (Lp.memLp g).comp_measurePreserving (preserving (ν := ν) hm hp)
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hs := (Lp.stronglyMeasurable g).comp_measurable hm
  apply (memLp_two_iff_integrable_sq_norm hs.integral_prod_left'.aestronglyMeasurable).mpr
  refine hi.integral_prod_right.mono' ?_ (hi.prod_left_ae.mono ?_)
  · exact (hs.integral_prod_left'.norm.pow _).aestronglyMeasurable
  intro x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_sq hx

def mean (hm : Measurable (uncurry R)) (hp : ∀ θ, MeasurePreserving (R θ) μ μ)
    (ν : Measure Θ) [IsProbabilityMeasure ν] (g : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (mem hm hp ν g).toLp _

theorem mean_ae (hm : Measurable (uncurry R)) (hp : ∀ θ, MeasurePreserving (R θ) μ μ)
    (ν : Measure Θ) [IsProbabilityMeasure ν] (g : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, mean hm hp ν g x = ∫ θ, g (R θ x) ∂ν :=
  (mem hm hp ν g).coeFn_toLp

theorem inner_mean (hm : Measurable (uncurry R)) (hp : ∀ θ, MeasurePreserving (R θ) μ μ)
    (ν : Measure Θ) [IsProbabilityMeasure ν] (f g : Lp ℂ 2 μ) :
    (∫ θ, ⟪f,Lp.compMeasurePreserving (R θ) (hp θ) g⟫_ℂ ∂ν) = ⟪f,mean hm hp ν g⟫_ℂ := by
  have h₁ := (Lp.memLp f).comp_measurePreserving (measurePreserving_snd (μ := ν))
  have h₂ := (Lp.memLp g).comp_measurePreserving (preserving (ν := ν) hm hp)
  have hi : Integrable (uncurry fun θ x => ⟪f x,g (R θ x)⟫_ℂ) (ν.prod μ) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (h₁.toLp _) (h₂.toLp _)).congr ?_
    filter_upwards [h₁.coeFn_toLp,h₂.coeFn_toLp] with z ha hb
    rw [ha,hb]
    rfl
  calc
    _ = ∫ θ, ∫ x, ⟪f x,g (R θ x)⟫_ℂ ∂μ ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      dsimp only
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving g (hp θ)] with x hx
      rw [hx]
      rfl
    _ = ∫ x, ∫ θ, ⟪f x,g (R θ x)⟫_ℂ ∂ν ∂μ := integral_integral_swap hi
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [mean_ae hm hp ν g] with x hx
      simp only [RCLike.inner_apply',hx]
      exact integral_const_mul (conj (f x)) (fun θ => g (R θ x))

end Strichartz.Free.OrbitMean
