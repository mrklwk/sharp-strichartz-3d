module

public import Strichartz.PlanarSectionTime
import all Strichartz.PlanarSectionTime
public import Strichartz.PlanarWeightedSections
import all Strichartz.PlanarWeightedSections
public import Strichartz.MultiplierGroundRest
import all Strichartz.MultiplierGroundRest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Scalar Gaussian sections and their exact unweighted masses. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens Gauss.Line.Fock Gauss.Line.Fock.Basis Gauss.OscTime Strichartz.Schmidt.Replace
set_option maxHeartbeats 1200000

namespace Gauss.Line.Fock.Basis

theorem evolved_form_one (a c : ℂ) (t : ℝ) (f g : LineH) :
    evolvedForm 1 a c t f g=⟪f,g⟫_ℂ := by
  rw [evolved_form_integral]
  simp only [movingWeight,Polynomial.eval_one,Complex.ofReal_one,one_mul]
  rw [← lineFlow_inner t f g,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  exact (RCLike.inner_apply' (lineFlow t f x) (lineFlow t g x)).symm

end Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

def finiteScalar {ι : Type} (S : Finset ι) (p : ι → PlaneH) (b : ι → ℂ)
    (t : ℝ) (x : Plane) : ℂ := ∑ i ∈ S, planeRep (p i) (t,x)*b i

theorem finite_section_ground {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (b : ι → ℂ) (G : LineH) (t : ℝ) (x : Plane) :
    finiteSection S p (fun i => b i • G) t x=finiteScalar S p b t x • G := by
  simp only [finiteSection,finiteScalar,mul_smul,Finset.sum_smul]

theorem finite_section_add {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (v w : ι → LineH) (t : ℝ) (x : Plane) :
    finiteSection S p (fun i => v i+w i) t x=
      finiteSection S p v t x+finiteSection S p w t x := by
  simp only [finiteSection,smul_add,Finset.sum_add_distrib]

theorem finite_section_orthogonal {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (w : ι → LineH) (G : LineH) (hw : ∀ i ∈ S,⟪G,w i⟫_ℂ=0) (t : ℝ) (x : Plane) :
    ⟪G,finiteSection S p w t x⟫_ℂ=0 := by
  simp only [finiteSection,inner_sum,inner_smul_right]
  exact sum_eq_zero fun i hi => by rw [hw i hi,mul_zero]

theorem section_mass_form {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (v : ι → LineH) (z : ℝ × Plane) :
    μ a z.1*‖finiteSection S p v z.1 z.2‖^2=
      (sectionTimeForm S S p p v v 1 a c z).re := by
  simp only [sectionTimeForm,evolved_form_one,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

include ha in
theorem section_mass {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (hp : Orthonormal ℂ p) (v : ι → LineH) :
    Integrable (fun z : ℝ × Plane => μ a z.1*‖finiteSection S p v z.1 z.2‖^2) ∧
      (∫ z : ℝ × Plane, μ a z.1*‖finiteSection S p v z.1 z.2‖^2)=
        ∑ i ∈ S, ‖v i‖^2 := by
  have hi := section_time_integrable ha (0:ℂ) S S p p v v 1
  have he := Complex.reCLM.integral_comp_comm hi
  rw [section_time_orthonormal ha (0:ℂ) S p hp] at he
  simp only [Complex.reCLM_apply] at he
  refine ⟨?_,?_⟩
  · simpa only [Function.comp_def,Complex.reCLM_apply,section_mass_form (c:=(0:ℂ))] using Complex.reCLM.integrable_comp hi
  · have he' : (∫ z : ℝ × Plane, μ a z.1*‖finiteSection S p v z.1 z.2‖^2)=
        (∑ i ∈ S, ∫ t : ℝ, (μ a t:ℂ)*evolvedForm 1 a 0 t (v i) (v i)).re := by
      simpa only [← section_mass_form (c:=(0:ℂ))] using he
    rw [he']
    simp only [Complex.re_sum]
    apply sum_congr rfl
    intro i hi'
    have ht := Complex.reCLM.integral_comp_comm (time_form_integrable ha (0:ℂ) 1 (v i) (v i))
    simp only [Complex.reCLM_apply] at ht
    have hr (f : LineH) : (⟪f,f⟫_ℂ).re=‖f‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) f).symm
    have he₀ : (∫ t : ℝ, (μ a t:ℂ)*evolvedForm 1 a 0 t (v i) (v i)).re=‖v i‖^2 := by
      rw [← ht]
      simp only [evolved_form_one,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,hr,
        integral_mul_const,μ_mass ha,one_mul]
    exact he₀

include ha c in
theorem scalar_weighted_square {ι : Type} (S : Finset ι) (g : PlaneH)
    (p : ι → PlaneH) (b : ι → ℂ) :
    Integrable (fun z : ℝ × Plane => 4*‖planeRep g z‖^2*‖finiteScalar S p b z.1 z.2‖^2) := by
  have hi := (weighted_section_square S g p (fun i => b i • unitPacket ha c)).1
  simpa only [finite_section_ground,norm_smul,ground_packet_norm,mul_one] using hi

include ha c in
theorem scalar_time_mass {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (hp : Orthonormal ℂ p) (b : ι → ℂ) :
    Integrable (fun z : ℝ × Plane => μ a z.1*‖finiteScalar S p b z.1 z.2‖^2) ∧
      (∫ z : ℝ × Plane, μ a z.1*‖finiteScalar S p b z.1 z.2‖^2)=
        ∑ i ∈ S, ‖b i‖^2 := by
  have h := section_mass ha S p hp (fun i => b i • unitPacket ha c)
  simpa only [finite_section_ground,norm_smul,ground_packet_norm,mul_one] using h

end Strichartz.Free
