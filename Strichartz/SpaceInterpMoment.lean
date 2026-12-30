module

public import Mathlib.Analysis.Calculus.ParametricIntegral
import all Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Hadamard
import all Mathlib.Analysis.Complex.Hadamard
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import all Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Laplace transforms of bounded real weights against complex densities -/
noncomputable section
open MeasureTheory Filter Complex.HadamardThreeLines
open scoped Topology
namespace Strichartz.Free.SpaceInterp
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : X → ℂ} {c : X → ℝ} {C : ℝ}

def expo (A : X → ℂ) (c : X → ℝ) (z : ℂ) (x : X) : ℂ :=
  A x * Complex.exp ((z - ↑(2/5 : ℝ)) * (c x : ℂ))

private theorem expo_meas (hm : Measurable A) (hc : Measurable c) (z : ℂ) :
    Measurable (expo A c z) :=
  hm.mul (measurable_const.mul hc.complex_ofReal).cexp

omit [MeasurableSpace X] in
private theorem expo_bound (hC : ∀ x, |c x| ≤ C) {z : ℂ} {B : ℝ}
    (hB : |z.re - 2/5| ≤ B) (x : X) :
    ‖expo A c z x‖ ≤ ‖A x‖ * Real.exp (B*C) := by
  rw [expo,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      Complex.sub_re,Complex.ofReal_re,mul_zero,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul hB (hC x) (abs_nonneg _) ((abs_nonneg _).trans hB)

private theorem expo_integrable (hm : Measurable A) (hi : Integrable A μ)
    (hc : Measurable c) (hC : ∀ x, |c x| ≤ C) (z : ℂ) :
    Integrable (expo A c z) μ := by
  refine (hi.norm.mul_const (Real.exp (|z.re - 2/5| * C))).mono'
    (expo_meas hm hc z).aestronglyMeasurable ?_
  exact ae_of_all _ (expo_bound hC le_rfl)

theorem expo_diff (hm : Measurable A) (hi : Integrable A μ)
    (hc : Measurable c) (hC : ∀ x, |c x| ≤ C) :
    Differentiable ℂ (fun z => ∫ x, expo A c z x ∂μ) := by
  intro z
  let B := |z.re - 2/5| + 1
  let S := {w : ℂ | |w.re - 2/5| < B}
  have hS : S ∈ 𝓝 z :=
    (isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const).mem_nhds
      (by change |z.re - 2/5| < |z.re - 2/5| + 1; linarith)
  let d := fun (w : ℂ) (x : X) => expo A c w x * (c x : ℂ)
  have he : ∀ᵐ x ∂μ, ∀ w ∈ S, ‖d w x‖ ≤ ‖A x‖ * Real.exp (B*C) * C := by
    refine ae_of_all _ fun x w hw => ?_
    dsimp only [d]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (expo_bound hC (le_of_lt hw) x) (hC x) (abs_nonneg _) (by positivity)
  have hd : ∀ᵐ x ∂μ, ∀ w ∈ S, HasDerivAt (fun v => expo A c v x) (d w x) w := by
    refine ae_of_all _ fun x w _ => ?_
    simpa only [d,expo,one_mul,mul_assoc] using
      ((((hasDerivAt_id' w).sub_const (↑(2/5 : ℝ) : ℂ)).mul_const (c x : ℂ)).cexp.const_mul (A x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := expo A c) (F' := d) hS
    (Eventually.of_forall fun w => (expo_meas hm hc w).aestronglyMeasurable)
    (expo_integrable hm hi hc hC z)
    ((expo_meas hm hc z).mul hc.complex_ofReal).aestronglyMeasurable he
    ((hi.norm.mul_const (Real.exp (B*C))).mul_const C) hd).2.differentiableAt

theorem expo_bdd (hi : Integrable A μ) (hC : ∀ x, |c x| ≤ C) :
    BddAbove ((norm ∘ (fun z => ∫ x, expo A c z x ∂μ)) '' verticalClosedStrip 0 1) := by
  refine ⟨∫ x, ‖A x‖ * Real.exp (1*C) ∂μ,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hz' : |z.re - 2/5| ≤ 1 := by
    change 0 ≤ z.re ∧ z.re ≤ 1 at hz
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact norm_integral_le_of_norm_le (hi.norm.mul_const (Real.exp (1*C)))
    (ae_of_all _ (expo_bound hC hz'))

end Strichartz.Free.SpaceInterp
