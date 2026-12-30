module

public import Strichartz.SixRadialProduct
import all Strichartz.SixRadialProduct

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Plancherel for the chirp variable b. We keep the physical frequency
b rather than the Fourier convention b/(2π), so the norm identity
has the factor 2π. -/
noncomputable section
open MeasureTheory Real Set
open scoped FourierTransform InnerProductSpace
namespace Strichartz.Free.Six.Radial
open Gauss.Line.Fock

def chirp (g : ℝ → ℂ) (b : ℝ) :=
  ∫ s, Complex.exp (↑(b*s)*Complex.I) * g s ∂halfLine

theorem chirp_eq (g : ℝ → ℂ) (b : ℝ) :
    chirp g b = 𝓕⁻ ((Ioi 0).indicator g) ((2*π)⁻¹*b) := by
  rw [chirp,halfLine,← integral_indicator measurableSet_Ioi,Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun s => ?_)
  have he : 2*π * ⟪s,(2*π)⁻¹*b⟫_ℝ = b*s := by
    change 2*π * ((2*π)⁻¹*b*s) = _
    field_simp
  dsimp only
  rw [he,smul_eq_mul]
  by_cases hs : s ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hs,indicator_of_mem hs]
  · rw [indicator_of_notMem hs,indicator_of_notMem hs,mul_zero]

theorem chirp_norm {g : ℝ → ℂ} (hg : MemLp g 2 halfLine) (hi : Integrable g halfLine) :
    Integrable (fun b => ‖chirp g b‖^2) ∧
      (∫ b, ‖chirp g b‖^2) = (2*π) * ∫ s, ‖g s‖^2 ∂halfLine := by
  let G := (Ioi (0:ℝ)).indicator g
  have hg' : MemLp G 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hg
  have hi' : Integrable G := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  let w : LineH := hg'.toLp _
  have hw : ⇑w =ᵐ[volume] G := hg'.coeFn_toLp
  have hf := Collision.inverse_fourier_ae w hw hi'
  have he : (fun t => ‖(DimFlow.fourier ℝ).symm w t‖^2) =ᵐ[volume]
      fun t => ‖𝓕⁻ G t‖^2 := by
    filter_upwards [hf] with t ht
    rw [ht]
  have hI := (line_norm_integrable ((DimFlow.fourier ℝ).symm w)).congr he
  simp_rw [chirp_eq]
  constructor
  · exact hI.comp_mul_left' (by positivity : (2*π)⁻¹ ≠ 0)
  rw [Measure.integral_comp_mul_left (fun t => ‖𝓕⁻ G t‖^2),
    ← integral_congr_ae he,← norm_sq,LinearIsometryEquiv.norm_map,
    inv_inv,abs_of_pos (by positivity : 0 < 2*π),smul_eq_mul,norm_sq,
    halfLine,← integral_indicator measurableSet_Ioi]
  congr 1
  apply integral_congr_ae
  filter_upwards [hw] with t ht
  rw [ht]
  by_cases hs : t ∈ Ioi (0:ℝ) <;> simp [G,hs]

def coefficient (n : ℕ) (A B : ℝ) (f : RadialH) (a b : ℝ) :=
  chirp (sample n A B f a) b

def field (n : ℕ) (A B : ℝ) (f : RadialH) (p : ℝ × ℝ) :=
  ‖coefficient n A B f p.1 p.2‖^2 / (4*π*p.1^2)

variable (n : ℕ) (A B : ℝ) (f : RadialH)

theorem coefficient_measurable : Measurable (Function.uncurry (coefficient n A B f)) := by
  let F := fun (p : ℝ × ℝ) (s : ℝ) => Complex.exp (↑(p.2*s)*Complex.I) * sample n A B f p.1 s
  have h : Measurable (Function.uncurry F) := by
    have hc : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.2)) := by fun_prop
    have hh : Measurable (fun q : (ℝ × ℝ) × ℝ => sample n A B f q.1.1 q.2) := by
      simpa only [Function.comp_def,Function.uncurry_def] using
        (sample_measurable n A B f).comp hc
    exact Measurable.mul (by fun_prop) hh
  exact (h.stronglyMeasurable.integral_prod_right (ν := halfLine)).measurable

theorem vertical :
    ∀ᵐ a ∂halfLine, Integrable (fun b => field n A B f (a,b)) ∧
      (∫ b, field n A B f (a,b)) = ∫ s, density n A B f (a,s) ∂halfLine := by
  filter_upwards [sample_mem n A B f,ae_restrict_mem measurableSet_Ioi] with a hm ha
  change 0 < a at ha
  obtain ⟨hi,he⟩ := chirp_norm hm (sample_integrable n A B f ha)
  refine ⟨hi.div_const (4*π*a^2),?_⟩
  simp only [field,coefficient,density,integral_div,he]
  field_simp
  ring

end Strichartz.Free.Six.Radial
