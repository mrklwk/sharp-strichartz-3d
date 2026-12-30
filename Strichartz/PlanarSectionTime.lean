module

public import Strichartz.PlanarSectionForms
import all Strichartz.PlanarSectionForms

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Fubini and time cancellation for finite Schmidt sections. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens Gauss.Line.Fock.Basis Gauss.OscTime
set_option maxHeartbeats 1400000

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

theorem free_plane_mass (p : PlaneH) (t : ℝ) :
    Integrable (fun x : Plane => ‖planeRep p (t,x)‖^2) ∧
      (∫ x : Plane, ‖planeRep p (t,x)‖^2)=‖p‖^2 := by
  have h := free_plane_pair p p t
  have hi := Complex.reCLM.integrable_comp h.1
  have he := Complex.reCLM.integral_comp_comm h.1
  rw [h.2,inner_self_eq_norm_sq_to_K] at he
  simp only [Complex.reCLM_apply,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.ofReal_re] at hi he
  refine ⟨hi,?_⟩
  change (∫ x : Plane, ‖planeRep p (t,x)‖^2)=((‖p‖:ℂ)^2).re at he
  simpa only [← Complex.ofReal_pow,Complex.ofReal_re] using he

include ha in
theorem weighted_plane_mass (p : PlaneH) :
    Integrable (fun z : ℝ × Plane => μ a z.1*‖planeRep p z‖^2) ∧
      (∫ z : ℝ × Plane, μ a z.1*‖planeRep p z‖^2)=‖p‖^2 := by
  have hm : Measurable (fun z : ℝ × Plane => μ a z.1*‖planeRep p z‖^2) :=
    ((μ_cont ha).measurable.comp measurable_fst).mul ((planeRep_measurable p).norm.pow_const _)
  rw [Measure.volume_eq_prod]
  have hi : Integrable (fun z : ℝ × Plane => μ a z.1*‖planeRep p z‖^2)
      (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall
      (fun t => (free_plane_mass p t).1.const_mul (μ a t)),?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (μ_pos ha _).le (sq_nonneg _)),integral_const_mul,(free_plane_mass p _).2]
    exact (μ_integrable ha).mul_const _
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [integral_const_mul,(free_plane_mass p _).2,integral_mul_const,μ_mass ha,one_mul]

include ha in
theorem plane_form_entry_integrable (P : ℝ[X]) (p q : PlaneH) (v w : LineH) :
    Integrable (fun z : ℝ × Plane =>
      (conj (planeRep p z)*planeRep q z)*((μ a z.1:ℂ)*evolvedForm P a c z.1 v w)) := by
  let C := polynomialBound P*‖v‖*‖w‖
  have hC : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (polynomialBound_pos P).le
      (norm_nonneg _)) (norm_nonneg _)
  have hB := ((weighted_plane_mass ha p).1.add (weighted_plane_mass ha q).1).const_mul C
  have hT := (time_form_integrable ha c P v w).aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ:=volume) (ν:=(volume:Measure Plane)))
  have hM := (((Complex.continuous_conj.measurable.comp (planeRep_measurable p)).mul
    (planeRep_measurable q)).aestronglyMeasurable).mul hT
  refine hB.mono' hM (.of_forall fun z => ?_)
  simp only [norm_mul,Complex.norm_conj,Complex.norm_real,
    Real.norm_of_nonneg (μ_pos ha z.1).le,Pi.add_apply]
  have he := evolved_form_bound P a c z.1 v w
  have hh : ‖planeRep p z‖*‖planeRep q z‖ ≤ ‖planeRep p z‖^2+‖planeRep q z‖^2 := by
    nlinarith only [sq_nonneg (‖planeRep p z‖-‖planeRep q z‖),sq_nonneg ‖planeRep p z‖,
      sq_nonneg ‖planeRep q z‖]
  calc
    _ ≤ (‖planeRep p z‖*‖planeRep q z‖)*(μ a z.1*C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (μ_pos ha z.1).le)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (‖planeRep p z‖^2+‖planeRep q z‖^2)*(μ a z.1*C) :=
      mul_le_mul_of_nonneg_right hh (mul_nonneg (μ_pos ha z.1).le hC)
    _ = _ := by ring

def sectionTimeForm {ι κ : Type} (S : Finset ι) (R : Finset κ)
    (p : ι → PlaneH) (q : κ → PlaneH) (v : ι → LineH) (w : κ → LineH)
    (P : ℝ[X]) (a c : ℂ) (z : ℝ × Plane) : ℂ :=
  (μ a z.1:ℂ)*evolvedForm P a c z.1 (finiteSection S p v z.1 z.2)
    (finiteSection R q w z.1 z.2)

theorem section_time_expansion {ι κ : Type} (S : Finset ι) (R : Finset κ)
    (p : ι → PlaneH) (q : κ → PlaneH) (v : ι → LineH) (w : κ → LineH)
    (P : ℝ[X]) (z : ℝ × Plane) :
    sectionTimeForm S R p q v w P a c z=
      ∑ i ∈ S, ∑ j ∈ R, (conj (planeRep (p i) z)*planeRep (q j) z)*
        ((μ a z.1:ℂ)*evolvedForm P a c z.1 (v i) (w j)) := by
  simp only [sectionTimeForm,evolved_form_operator,finite_section_form,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

include ha in
theorem section_time_integrable {ι κ : Type} (S : Finset ι) (R : Finset κ)
    (p : ι → PlaneH) (q : κ → PlaneH) (v : ι → LineH) (w : κ → LineH) (P : ℝ[X]) :
    Integrable (sectionTimeForm S R p q v w P a c) := by
  change Integrable (fun z => sectionTimeForm S R p q v w P a c z)
  simp_rw [section_time_expansion]
  exact integrable_finsetSum S fun i _ => integrable_finsetSum R fun j _ =>
    plane_form_entry_integrable ha c P (p i) (q j) (v i) (w j)

include ha in
theorem section_time_orthonormal {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (hp : Orthonormal ℂ p) (v w : ι → LineH) (P : ℝ[X]) :
    (∫ z : ℝ × Plane, sectionTimeForm S S p p v w P a c z)=
      ∑ i ∈ S, ∫ t : ℝ, (μ a t:ℂ)*evolvedForm P a c t (v i) (w i) := by
  rw [Measure.volume_eq_prod,integral_prod _ (section_time_integrable ha c S S p p v w P)]
  change (∫ t : ℝ, ∫ x : Plane, (μ a t:ℂ)*evolvedForm P a c t
    (finiteSection S p v t x) (finiteSection S p w t x))=_
  calc
    _ = ∫ t : ℝ, (μ a t:ℂ)*(∫ x : Plane, evolvedForm P a c t
        (finiteSection S p v t x) (finiteSection S p w t x)) := by
      apply integral_congr_ae
      filter_upwards with t
      exact integral_const_mul _ _
    _ = ∫ t : ℝ, ∑ i ∈ S, (μ a t:ℂ)*evolvedForm P a c t (v i) (w i) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [(plane_section_evolved S p hp v w P a c t).2,Finset.mul_sum]
    _ = _ := integral_finsetSum S fun i _ => time_form_integrable ha c P (v i) (w i)

theorem section_correction_zero {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (hp : Orthonormal ℂ p) (b : ι → ℂ) (w : ι → LineH)
    (hw : ∀ i ∈ S, ⟪Gauss.Line.Fock.unitPacket ha c,w i⟫_ℂ=0) :
    Integrable (sectionTimeForm S S p p (fun i => b i • Gauss.Line.Fock.unitPacket ha c)
      w Strichartz.Schmidt.Replace.correctionPolynomial a c) ∧
      (∫ z : ℝ × Plane, (sectionTimeForm S S p p
        (fun i => b i • Gauss.Line.Fock.unitPacket ha c)
          w Strichartz.Schmidt.Replace.correctionPolynomial a c z).re)=0 := by
  let P := Strichartz.Schmidt.Replace.correctionPolynomial
  have hi := section_time_integrable ha c S S p p
    (fun i => b i • Gauss.Line.Fock.unitPacket ha c) w P
  refine ⟨hi,?_⟩
  have he := Complex.reCLM.integral_comp_comm hi
  rw [section_time_orthonormal ha c S p hp] at he
  simp only [Complex.reCLM_apply,Complex.re_sum] at he
  rw [he]
  apply sum_eq_zero
  intro i hi'
  have he' := Complex.reCLM.integral_comp_comm
    (time_form_integrable ha c P (b i • Gauss.Line.Fock.unitPacket ha c) (w i))
  have hz := Strichartz.Schmidt.Replace.correction_real_cancellation ha c (b i) (w i) (hw i hi')
  simp only [P,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at he'
  rw [hz] at he'
  exact he'.symm

end Strichartz.Free
