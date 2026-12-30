module

public import Mathlib.Analysis.Fourier.LpSpace
import all Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import all Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import StrichartzSharp57
import all StrichartzSharp57

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The sharp Schrödinger Strichartz inequality in three dimensions

The spatial space is the Euclidean Hilbert product of three real coordinates.
The evolution is Mathlib's L² Fourier transform, followed by multiplication by
exp(-4π²it‖ξ‖²), followed by the inverse Fourier transform.

The result includes existence of measurable spacetime representatives, the
sharp estimate for every representative, and equality for the explicit unit
Gaussian π^(-3/4) exp(-‖x‖²/2). Thus the sharpness statement identifies the
extremizing input directly. It does not classify all extremizers. -/
noncomputable section
open MeasureTheory

namespace PalomarStrichartz

abbrev R3 := WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)
abbrev H := Lp ℂ 2 (volume : Measure R3)

def phase (t : ℝ) (ξ : R3) : ℂ :=
  Complex.exp (((-4*Real.pi^2*t*‖ξ‖^2:ℝ):ℂ)*Complex.I)

theorem unit_phase (t : ℝ) (ξ : R3) : ‖phase t ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

def multiplier (t : ℝ) (f : H) : H :=
  MemLp.toLp (fun ξ => phase t ξ * f ξ) (by
    have h : Continuous (phase t) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_const (X := R3) (y := -4*Real.pi^2*t)).mul
          ((continuous_norm (E := R3)).pow 2))).mul_const Complex.I)
    refine (Lp.memLp f).congr_norm
      (h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    exact Filter.Eventually.of_forall fun ξ =>
      ((Complex.norm_mul (phase t ξ) (f ξ)).trans
        ((congrArg (· * ‖f ξ‖) (unit_phase t ξ)).trans (one_mul _))).symm)

def evolution (t : ℝ) (f : H) : H :=
  (Lp.fourierTransformₗᵢ R3 ℂ).symm
    (multiplier t (Lp.fourierTransformₗᵢ R3 ℂ f))

def IsEvolution (f : H) (u : ℝ × R3 → ℂ) : Prop :=
  Measurable u ∧
    ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(evolution t f)

def sharpConstant : ℝ :=
  ((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)

def gaussianFunction (x : R3) : ℂ :=
  ((Real.pi ^ (-3/4:ℝ) * Real.exp (-‖x‖^2/2) : ℝ) : ℂ)

theorem sharp_three_dimensional :
    (∀ f : H, ∃ u : ℝ × R3 → ℂ, IsEvolution f u) ∧
    (∀ (f : H) (u : ℝ × R3 → ℂ), IsEvolution f u →
      eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
        ENNReal.ofReal (sharpConstant*‖f‖)) ∧
    (∃ (f : H) (u : ℝ × R3 → ℂ), ‖f‖=1 ∧
      (⇑f =ᵐ[volume] gaussianFunction) ∧ IsEvolution f u ∧
      eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume =
        ENNReal.ofReal sharpConstant) := by
  have he (t : ℝ) (f : H) : evolution t f = Strichartz.Free.flow t f := rfl
  have representative (f : H) : IsEvolution f (Strichartz.Free.rep f) := by
    refine ⟨(Strichartz.Free.version f).1, ?_⟩
    exact Filter.Eventually.of_forall fun t => by
      rw [he]
      exact (Strichartz.Free.version f).2 t
  refine ⟨fun f => ⟨Strichartz.Free.rep f, representative f⟩, ?_, ?_⟩
  · intro f u hu
    apply Strichartz.Free.sharp_estimate57 hu.1
    simpa only [he] using hu.2
  · refine ⟨Strichartz.Free.gaussian, Strichartz.Free.rep Strichartz.Free.gaussian,
      Strichartz.Free.gaussian_attains57.1,
      Strichartz.Free.gaussian_ae, representative _, ?_⟩
    exact Strichartz.Free.gaussian_attains57.2.trans
      Strichartz.Free.sharp_constant57

#print axioms sharp_three_dimensional
end PalomarStrichartz
