module

public import Strichartz.PlanarSectionTime
import all Strichartz.PlanarSectionTime
public import Strichartz.MultiplierGroundRest
import all Strichartz.MultiplierGroundRest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The complete parity energy integrates diagonally over finite planar
orthonormal families. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.Schmidt.Replace
set_option maxHeartbeats 1200000

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

def hermiteSelectLinear (K : Set ℕ) : LineH →ₗ[ℂ] LineH where
  toFun := hermiteSelect ha c K
  map_add' f g := by
    classical
    apply (shifted ha c).repr.injective
    ext n
    simp only [hermite_select_repr,map_add,lp.coeFn_add,Pi.add_apply]
    by_cases hn : n ∈ K <;> simp [Set.indicator,hn]
  map_smul' z f := by
    classical
    apply (shifted ha c).repr.injective
    ext n
    simp only [hermite_select_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,RingHom.id_apply]
    by_cases hn : n ∈ K <;> simp [Set.indicator,hn]

theorem hermite_select_section {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (v : ι → LineH) (K : Set ℕ) (t : ℝ) (x : Lens.Plane) :
    hermiteSelect ha c K (finiteSection S p v t x)=
      finiteSection S p (fun i => hermiteSelect ha c K (v i)) t x := by
  change hermiteSelectLinear ha c K (∑ i ∈ S, planeRep (p i) (t,x) • v i)=_
  simp only [map_sum,map_smul]
  rfl

end Strichartz.Free.Gauss.Line.Fock.Basis
namespace Strichartz.Free
open Lens Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace Gauss.OscTime
set_option maxHeartbeats 1200000
variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

theorem section_parity_expansion {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (v : ι → LineH) (z : ℝ × Plane) :
    multiplierEnergy ha c (finiteSection S p v z.1 z.2) z.1=
      (sectionTimeForm S S p p
        (fun i => hermiteSelect ha c evenModes (v i))
        (fun i => hermiteSelect ha c evenModes (v i)) evenPolynomial a c z).re+
      (sectionTimeForm S S p p
        (fun i => hermiteSelect ha c evenModesᶜ (v i))
        (fun i => hermiteSelect ha c evenModesᶜ (v i)) oddPolynomial a c z).re := by
  simp only [multiplier_energy_form,parityForm,hermite_select_section,sectionTimeForm,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_add]

theorem section_parity_integrable {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (v : ι → LineH) :
    Integrable (fun z : ℝ × Plane => multiplierEnergy ha c (finiteSection S p v z.1 z.2) z.1) := by
  simp_rw [section_parity_expansion]
  exact (Complex.reCLM.integrable_comp (section_time_integrable ha c S S p p _ _ evenPolynomial)).add
    (Complex.reCLM.integrable_comp (section_time_integrable ha c S S p p _ _ oddPolynomial))

theorem section_parity_sum {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (hp : Orthonormal ℂ p) (v : ι → LineH) :
    (∫ z : ℝ × Plane, multiplierEnergy ha c (finiteSection S p v z.1 z.2) z.1)=
      ∑ i ∈ S, ∫ t : ℝ, multiplierEnergy ha c (v i) t := by
  let e := fun i => hermiteSelect ha c evenModes (v i)
  let o := fun i => hermiteSelect ha c evenModesᶜ (v i)
  have he := section_time_integrable ha c S S p p e e evenPolynomial
  have ho := section_time_integrable ha c S S p p o o oddPolynomial
  have heR := Complex.reCLM.integrable_comp he
  have hoR := Complex.reCLM.integrable_comp ho
  have heI := Complex.reCLM.integral_comp_comm he
  have hoI := Complex.reCLM.integral_comp_comm ho
  simp only [Function.comp_def,Complex.reCLM_apply] at heR hoR heI hoI
  simp_rw [section_parity_expansion]
  rw [integral_add heR hoR,heI,hoI,
    section_time_orthonormal ha c S p hp,section_time_orthonormal ha c S p hp]
  simp only [Complex.reCLM_apply,Complex.re_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h₁ := real_form_time_integrable ha c evenPolynomial (e i) (e i)
  have h₂ := real_form_time_integrable ha c oddPolynomial (o i) (o i)
  have he' := Complex.reCLM.integral_comp_comm (time_form_integrable ha c evenPolynomial (e i) (e i))
  have ho' := Complex.reCLM.integral_comp_comm (time_form_integrable ha c oddPolynomial (o i) (o i))
  simp only [Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at he' ho'
  rw [← he',← ho',← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards with t
  simp only [multiplier_energy_form,parityForm,e,o,mul_add]

end Strichartz.Free
