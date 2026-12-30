module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import all Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import all Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Gaussian characters on the paraboloid -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free

abbrev Spacetime (E : Type) := WithLp 2 (E × ℝ)

variable {E : Type} [NormedAddCommGroup E]

def momentum (x : E) : Spacetime E := WithLp.toLp 2 (x,-2*π*‖x‖^2)
def pairMomentum (z : E × E) : Spacetime E := momentum z.1 + momentum z.2
def tripleMomentum (z : E × E × E) : Spacetime E := momentum z.1 + pairMomentum z.2
def collisionWeight (z : Spacetime E) := Real.exp (z.ofLp.2 / (2*π))

theorem continuous_momentum : Continuous (momentum (E := E)) := by
  unfold momentum
  fun_prop

theorem continuous_pairMomentum : Continuous (pairMomentum (E := E)) :=
  (continuous_momentum.comp continuous_fst).add (continuous_momentum.comp continuous_snd)

theorem continuous_tripleMomentum : Continuous (tripleMomentum (E := E)) :=
  (continuous_momentum.comp continuous_fst).add (continuous_pairMomentum.comp continuous_snd)

theorem continuous_collisionWeight : Continuous (collisionWeight (E := E)) := by
  unfold collisionWeight
  fun_prop

omit [NormedAddCommGroup E] in
theorem collisionWeight_pos (z : Spacetime E) : 0 < collisionWeight z := exp_pos _

theorem collisionWeight_momentum (x : E) : collisionWeight (momentum x) = exp (-‖x‖^2) := by
  change exp (-2*π*‖x‖^2 / (2*π)) = _
  congr 1
  field_simp

theorem collisionWeight_add (x y : Spacetime E) :
    collisionWeight (x+y) = collisionWeight x * collisionWeight y := by
  change exp ((x.ofLp.2+y.ofLp.2)/(2*π)) = _
  rw [add_div,exp_add]
  rfl

variable [InnerProductSpace ℝ E]

def gaussianChar (b z : Spacetime E) : ℂ :=
  (collisionWeight z : ℂ) * Complex.exp ((⟪z,b⟫_ℝ : ℂ) * Complex.I)

theorem continuous_gaussianChar (b : Spacetime E) : Continuous (gaussianChar b) :=
  (Complex.continuous_ofReal.comp continuous_collisionWeight).mul (by fun_prop)

theorem gaussianChar_add (b x y : Spacetime E) :
    gaussianChar b (x+y) = gaussianChar b x * gaussianChar b y := by
  unfold gaussianChar
  rw [collisionWeight_add,Complex.ofReal_mul,inner_add_left,Complex.ofReal_add,
    add_mul,Complex.exp_add]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussianChar_mem (b : Spacetime E) :
    MemLp (fun x => gaussianChar b (momentum x)) 2 volume := by
  have hm : Continuous (fun x => gaussianChar b (momentum x)) :=
    (continuous_gaussianChar b).comp continuous_momentum
  apply (memLp_two_iff_integrable_sq_norm (μ := volume) hm.aestronglyMeasurable).mpr
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (2:ℂ)) (by norm_num) 0 (0 : E)
  refine h.norm.congr ?_
  filter_upwards with x
  rw [gaussianChar,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,collisionWeight_momentum,Complex.norm_exp]
  rw [sq (Real.exp _),← Real.exp_add]
  have he : -(2:ℂ) * (‖x‖:ℂ)^2 + 0 * (⟪(0:E),x⟫_ℝ:ℂ) =
      ((-‖x‖^2 + -‖x‖^2 : ℝ) : ℂ) := by push_cast; ring
  rw [he,Complex.ofReal_re]

def gaussianSet (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Set (Lp ℂ 2 (volume : Measure E)) :=
  {u | ∃ b : Spacetime E, ∀ᵐ x ∂volume, u x = gaussianChar b (momentum x)}

theorem gaussianChar_exists (b : Spacetime E) :
    ∃ v ∈ gaussianSet E, ∀ᵐ x ∂volume, v x = gaussianChar b (momentum x) :=
  ⟨(gaussianChar_mem b).toLp _,⟨b,(gaussianChar_mem b).coeFn_toLp⟩,
    (gaussianChar_mem b).coeFn_toLp⟩

end Strichartz.Free
