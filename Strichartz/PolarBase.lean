module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import all Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import all Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import all Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

public import Mathlib.Analysis.Calculus.Deriv.Pow
import all Mathlib.Analysis.Calculus.Deriv.Pow
import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Radial energy and the full angular period
In the relative plane the energy variable is the square of the radius.
This change turns the radial factor in area measure into a constant.
-/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Strichartz.Free.Polar

def energy : Measure ℝ := ENNReal.ofReal π • volume.restrict (Ioi (0 : ℝ))

instance : SigmaFinite energy := by
  change SigmaFinite (Real.toNNReal π • (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
  infer_instance

theorem energy_pos : ∀ᵐ ρ ∂energy, 0 < ρ :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioi) (ENNReal.ofReal π)

theorem energy_substitution (g : ℝ → ℝ≥0∞) :
    (∫⁻ ρ, ENNReal.ofReal (2*π)⁻¹ * g (√ρ) ∂energy) =
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * g r := by
  let f := fun r : ℝ => r^2
  have him : f '' Ioi (0:ℝ) = Ioi (0:ℝ) := by
    ext y
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact pow_pos (mem_Ioi.mp hr) 2
    · intro hy
      exact ⟨√y,Real.sqrt_pos.mpr hy,Real.sq_sqrt (mem_Ioi.mp hy).le⟩
  have hd : ∀ r ∈ Ioi (0:ℝ), HasDerivWithinAt f (2*r) (Ioi 0) r := by
    intro r _
    simpa [f,two_mul] using ((hasDerivAt_id' r).fun_pow 2).hasDerivWithinAt (s := Ioi (0:ℝ))
  have hm : MonotoneOn f (Ioi 0) :=
    fun _ ha _ _ hab => pow_le_pow_left₀ (mem_Ioi.mp ha).le hab 2
  have h := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hd hm
    (fun ρ => ENNReal.ofReal (2*π)⁻¹ * g (√ρ))
  rw [him] at h
  rw [energy,lintegral_smul_measure,smul_eq_mul,h,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hp := Real.pi_pos
  have hr₀ := (mem_Ioi.mp hr).le
  dsimp only [f]
  rw [Real.sqrt_sq hr₀,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul hp.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

def turn (p : ℝ × ℝ) := (-p.2,p.1)

theorem turn_preserving : MeasurePreserving turn volume volume := by
  rw [Measure.volume_eq_prod]
  exact (((LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving).prod
    (MeasurePreserving.id (volume : Measure ℝ))).comp Measure.measurePreserving_swap

theorem shift_angle {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ θ in Ioc (-(π/2)) (π/2+π), g θ) =
      ∫⁻ θ in Ioo (-π) π, g (θ + π/2) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (π/2)).setLIntegral_comp_preimage
    (measurableSet_Ioc (a := -(π/2)) (b := π/2+π)) hg
  have he : (· + π/2) ⁻¹' Ioc (-(π/2)) (π/2+π) = Ioc (-π) π := by
    ext x
    simp only [mem_preimage,mem_Ioc]
    constructor <;> intro hx <;> constructor <;> linarith
  rw [he, ← restrict_Ioo_eq_restrict_Ioc] at h
  exact h.symm

theorem polar_lintegral {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r *
      ∫⁻ θ in Ioo (-π) π, f (r * cos (θ+π/2),r * sin (θ+π/2))) = ∫⁻ x, f x := by
  have h := lintegral_comp_polarCoord_symm (fun z => f (turn z))
  rw [turn_preserving.lintegral_comp hf] at h
  rw [← h, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by
      exact ((measurable_fst.ennreal_ofReal).mul (hf.comp
        ((turn_preserving.measurable).comp continuous_polarCoord_symm.measurable))).aemeasurable)]
  refine lintegral_congr fun r => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  simp only [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,mul_neg,smul_eq_mul,turn,
    polarCoord_symm_apply]

end Strichartz.Free.Polar
