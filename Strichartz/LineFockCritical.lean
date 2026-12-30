module

public import Strichartz.LineFockCompact
import all Strichartz.LineFockCompact

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The critical points at positive levels form an area-zero set.
On a vertical line of real part x the conjugate is 2x-z. Hence the
critical equation is the restriction of an entire equation, which can
vanish identically for at most one x. -/
noncomputable section
open MeasureTheory Real Filter Metric Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model

theorem zeros_countable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : ¬ ∀ z, f z = 0) :
    {z | f z = 0}.Countable := by
  have hd : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  haveI : DiscreteTopology {z | f z = 0} := by
    rw [discreteTopology_subtype_iff]
    intro z _
    apply bot_unique
    apply disjoint_iff_inf_le.mp
    rw [disjoint_principal_right]
    by_contra hp
    apply hn
    have h : ∃ᶠ w in 𝓝[≠] z, f w = 0 := hp
    exact fun w => hd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ z) h (mem_univ w)
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

def vertical_eq (A : ℂ → ℂ) (x : ℝ) (z : ℂ) := deriv A z - (2*x-z)*A z

theorem exceptional {A : ℂ → ℂ} {w : ℂ} (hw : A w ≠ 0) :
    {x : ℝ | ∀ z, vertical_eq A x z = 0}.Subsingleton := by
  intro x hx y hy
  have he : ((x:ℂ)-y)*A w = 0 := by
    have h₁ := hx w
    have h₂ := hy w
    unfold vertical_eq at h₁ h₂
    linear_combination (h₂-h₁)/2
  exact Complex.ofReal_injective (sub_eq_zero.mp (mul_eq_zero.mp he |>.resolve_right hw))

theorem critical_null {A : ℂ → ℂ} (ha : Differentiable ℂ A) {w : ℂ} (hw : A w ≠ 0) :
    ∀ᵐ z ∂(volume : Measure ℂ), deriv A z ≠ conj z * A z := by
  have hd : Differentiable ℂ (deriv A) := fun z => (ha.analyticAt z).deriv.differentiableAt
  have hm : MeasurableSet {p : ℝ × ℝ | vertical_eq A p.1 (Complex.mk p.1 p.2) ≠ 0} := by
    have hc : Continuous (fun p : ℝ × ℝ => vertical_eq A p.1 (Complex.mk p.1 p.2)) := by
      have he : Continuous (fun p : ℝ × ℝ => Complex.mk p.1 p.2) :=
        Complex.equivRealProdCLM.symm.continuous
      have h₁ := ha.continuous
      have h₂ := hd.continuous
      unfold vertical_eq
      fun_prop
    exact (isClosed_eq hc continuous_const).isOpen_compl.measurableSet
  have h : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
      vertical_eq A p.1 (Complex.mk p.1 p.2) ≠ 0 := by
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
    have hx : ∀ᵐ x ∂(volume : Measure ℝ), ¬ ∀ z, vertical_eq A x z = 0 := by
      rw [ae_iff]
      simpa only [not_not] using (exceptional hw).countable.measure_zero volume
    filter_upwards [hx] with x hx
    have hf : Differentiable ℂ (vertical_eq A x) := by unfold vertical_eq; fun_prop
    have hi : Function.Injective (fun y : ℝ => Complex.mk x y) :=
      fun _ _ he => congrArg Complex.im he
    rw [ae_iff]
    simpa only [not_not,ne_eq,preimage_setOf_eq] using
      ((zeros_countable hf hx).preimage hi).measure_zero volume
  filter_upwards [Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h] with z hz
  have hz' : vertical_eq A z.re z ≠ 0 := hz
  have hc : 2*(z.re:ℂ)-z = conj z := by apply Complex.ext <;> simp; ring
  rw [vertical_eq,hc,sub_ne_zero] at hz'
  exact hz'

end Strichartz.Free.Gauss.Line.Fock
