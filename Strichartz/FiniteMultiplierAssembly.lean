module

public import Strichartz.PlanarSectionMass
import all Strichartz.PlanarSectionMass
public import Strichartz.PlanarSectionParity
import all Strichartz.PlanarSectionParity
public import Strichartz.MultiplierWeightedTime
import all Strichartz.MultiplierWeightedTime

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The Gaussian multiplier after integrating all spatial variables,
for an arbitrary finite planar orthonormal family. The correction term
vanishes and all integrability is proved. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens Gauss.Line.Fock Gauss.Line.Fock.Basis Gauss.OscTime Strichartz.Schmidt.Replace
set_option maxHeartbeats 1800000

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

def planeMassParameter (a : ℂ) (g : PlaneH) (z : ℝ × Plane) : ℝ :=
  4*‖planeRep g z‖^2/μ a z.1

include ha in
theorem plane_mass_parameter_nonneg (g : PlaneH) (z : ℝ × Plane) :
    0 ≤ planeMassParameter a g z := div_nonneg (by positivity) (μ_pos ha z.1).le

include ha in
theorem plane_mass_parameter_measurable (g : PlaneH) : Measurable (planeMassParameter a g) :=
  (measurable_const.mul ((planeRep_measurable g).norm.pow_const 2)).div
    ((μ_cont ha).measurable.comp measurable_fst)

include ha in
theorem plane_mass_parameter_cancel (g : PlaneH) (z : ℝ × Plane) :
    μ a z.1*planeMassParameter a g z=4*‖planeRep g z‖^2 := by
  unfold planeMassParameter
  exact mul_div_cancel₀ _ (μ_pos ha z.1).ne'

def finiteMultiplier {ι : Type} (S : Finset ι) (g : PlaneH) (p : ι → PlaneH)
    (b : ι → ℂ) (w : ι → LineH) (z : ℝ × Plane) : ℝ :=
  kappa*(planeMassParameter a g z)^(2/3:ℝ)*
    (sectionTimeForm S S p p
      (fun i => b i • unitPacket ha c+w i) (fun i => b i • unitPacket ha c+w i)
      Polynomial.X a c z).re

theorem finite_multiplier_nonneg {ι : Type} (S : Finset ι) (g : PlaneH)
    (p : ι → PlaneH) (b : ι → ℂ) (w : ι → LineH) (z : ℝ × Plane) :
    0 ≤ finiteMultiplier ha c S g p b w z := by
  have h := weighted_multiplier_nonneg ha c (fun _ => planeMassParameter a g z)
    (fun _ => plane_mass_parameter_nonneg ha g z) (finiteScalar S p b z.1 z.2)
    (finiteSection S p w z.1 z.2) z.1
  simp only [weightedMultiplier] at h
  simp only [finiteMultiplier,sectionTimeForm,finite_section_add,finite_section_ground,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  convert h using 1
  ring

theorem finite_multiplier_assembly {ι : Type} (S : Finset ι) (g : PlaneH)
    (p : ι → PlaneH) (hp : Orthonormal ℂ p) (b : ι → ℂ) (w : ι → LineH)
    (hw : ∀ i ∈ S,⟪unitPacket ha c,w i⟫_ℂ=0) :
    Integrable (finiteMultiplier ha c S g p b w) ∧
      (∫ z : ℝ × Plane, finiteMultiplier ha c S g p b w z) ≤
        A*(∫ z : ℝ × Plane,4*‖planeRep g z‖^2*‖finiteScalar S p b z.1 z.2‖^2)+
        B*(∑ i ∈ S,‖b i‖^2)+
        E*(∫ z : ℝ × Plane,4*‖planeRep g z‖^2*‖finiteSection S p w z.1 z.2‖^2)+
        ∑ i ∈ S,∫ t : ℝ,multiplierEnergy ha c (w i) t := by
  let R₁ := fun z : ℝ × Plane => A*(4*‖planeRep g z‖^2*‖finiteScalar S p b z.1 z.2‖^2)
  let R₂ := fun z : ℝ × Plane => B*(μ a z.1*‖finiteScalar S p b z.1 z.2‖^2)
  let R₃ := fun z : ℝ × Plane => E*(4*‖planeRep g z‖^2*‖finiteSection S p w z.1 z.2‖^2)
  let R₄ := fun z : ℝ × Plane => multiplierEnergy ha c (finiteSection S p w z.1 z.2) z.1
  let R₅ := fun z : ℝ × Plane => 2*(sectionTimeForm S S p p
    (fun i => b i • unitPacket ha c) w correctionPolynomial a c z).re
  have hi₁ : Integrable R₁ := (scalar_weighted_square ha c S g p b).const_mul A
  have hi₂ : Integrable R₂ := (scalar_time_mass ha c S p hp b).1.const_mul B
  have hi₃ : Integrable R₃ := (weighted_section_square S g p w).1.const_mul E
  have hi₄ : Integrable R₄ := section_parity_integrable ha c S p w
  have hC := section_correction_zero ha c S p hp b w hw
  have hi₅ : Integrable R₅ := (Complex.reCLM.integrable_comp hC.1).const_mul 2
  have hmajor (z : ℝ × Plane) :
      finiteMultiplier ha c S g p b w z ≤ (R₁+R₂+R₃+R₄+R₅) z := by
    have h := mul_le_mul_of_nonneg_left
      (multiplier_moving_form ha c z.1 (plane_mass_parameter_nonneg ha g z)
        (finiteScalar S p b z.1 z.2) (finiteSection S p w z.1 z.2)
        (finite_section_orthogonal S p w (unitPacket ha c) hw z.1 z.2)) (μ_pos ha z.1).le
    have hx := plane_mass_parameter_cancel ha g z
    simp only [finiteMultiplier,sectionTimeForm,finite_section_add,finite_section_ground,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Pi.add_apply,R₁,R₂,R₃,R₄,R₅,multiplier_energy_form]
    convert h using 1 <;> (try rw [← hx]) <;> ring
  have hiR := (((hi₁.add hi₂).add hi₃).add hi₄).add hi₅
  have hM : AEStronglyMeasurable (finiteMultiplier ha c S g p b w) := by
    have hX := plane_mass_parameter_measurable ha g
    have hpow : Measurable (fun z : ℝ × Plane => (planeMassParameter a g z)^(2/3:ℝ)) := by
      fun_prop
    exact (hpow.aestronglyMeasurable.const_mul kappa).mul
      (Complex.reCLM.integrable_comp (section_time_integrable ha c S S p p
        (fun i => b i • unitPacket ha c+w i) (fun i => b i • unitPacket ha c+w i)
        Polynomial.X)).aestronglyMeasurable
  have hiL := hiR.mono_nonneg hM (.of_forall (finite_multiplier_nonneg ha c S g p b w))
    (.of_forall hmajor)
  refine ⟨hiL,?_⟩
  have h := integral_mono hiL hiR hmajor
  have he : (∫ z : ℝ × Plane,(R₁+R₂+R₃+R₄+R₅) z)=
      A*(∫ z : ℝ × Plane,4*‖planeRep g z‖^2*‖finiteScalar S p b z.1 z.2‖^2)+
      B*(∑ i ∈ S,‖b i‖^2)+
      E*(∫ z : ℝ × Plane,4*‖planeRep g z‖^2*‖finiteSection S p w z.1 z.2‖^2)+
      ∑ i ∈ S,∫ t : ℝ,multiplierEnergy ha c (w i) t := by
    change (∫ z : ℝ × Plane,R₁ z+R₂ z+R₃ z+R₄ z+R₅ z)=_
    erw [integral_add (((hi₁.add hi₂).add hi₃).add hi₄) hi₅,
      integral_add ((hi₁.add hi₂).add hi₃) hi₄,integral_add (hi₁.add hi₂) hi₃,
      integral_add hi₁ hi₂]
    simp only [R₁,R₂,R₃,R₄,R₅,integral_const_mul,(scalar_time_mass ha c S p hp b).2,
      section_parity_sum ha c S p hp w,hC.2,mul_zero,add_zero]
  rwa [he] at h

end Strichartz.Free
