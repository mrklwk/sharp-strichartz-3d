module

public import Strichartz.LineFockInverse
import all Strichartz.LineFockInverse

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Absolute continuity of the distribution of coherent overlaps.
Even through critical levels this follows by analytic slicing. -/
noncomputable section
open MeasureTheory Real Filter Metric Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model

variable {A : ℂ → ℂ}

theorem analytic_norm_square {f : ℝ → ℂ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun t => ‖f t‖^2) x := by
  simp only [Complex.sq_norm,Complex.normSq_apply]
  have h₁ := (Complex.reCLM.analyticAt _).comp hf
  have h₂ := (Complex.imCLM.analyticAt _).comp hf
  exact (h₁.mul h₁).add (h₂.mul h₂)

theorem vertical_analytic (ha : Differentiable ℂ A) (x y : ℝ) :
    AnalyticAt ℝ (fun t => overlap A (Complex.mk x t)) y := by
  have he : AnalyticAt ℝ (fun t => Complex.mk x t) y := by
    have h₁ : (fun t => Complex.mk x t) = (fun t : ℝ => (x:ℂ) + (t:ℂ)*Complex.I) := by
      funext t; exact (Complex.re_add_im (Complex.mk x t)).symm
    rw [h₁]
    exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt y).mul analyticAt_const)
  letI hh : IsScalarTower ℝ ℂ ℂ := ⟨fun r z w => by simp [Complex.real_smul,mul_assoc]⟩
  have hc : AnalyticAt ℝ A (Complex.mk x y) := @AnalyticAt.restrictScalars ℝ _ ℂ ℂ _ _ _ _ ℂ _ _ _ hh _ hh A _ (ha.analyticAt _)
  exact (analyticAt_rexp.comp (analytic_norm_square he).neg).mul
    (analytic_norm_square (hc.comp he))

theorem vertical_nonconstant (ha : Differentiable ℂ A)
    (hk : ∀ x, 0 < x → IsCompact {z | x ≤ overlap A z}) {w : ℂ} (hw : A w ≠ 0) (x : ℝ) :
    ¬ ∀ z, deriv (fun t => overlap A (Complex.mk x t)) z = 0 := by
  intro he
  have hn : ¬ ∀ z, A z = 0 := fun h => hw (h w)
  have hi : Function.Injective (fun y : ℝ => Complex.mk x y) :=
    fun _ _ h => congrArg Complex.im h
  have hn' : ∀ᵐ y ∂(volume : Measure ℝ), A (Complex.mk x y) ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,preimage_setOf_eq] using
      ((zeros_countable ha hn).preimage hi).measure_zero volume
  obtain ⟨t,ht⟩ := hn'.exists
  have hp : 0 < overlap A (Complex.mk x t) := by
    rw [overlap]
    exact mul_pos (exp_pos _) (pow_pos (norm_pos_iff.mpr ht) 2)
  obtain ⟨R,hR⟩ := (hk _ hp).isBounded.subset_closedBall 0
  have hc := is_const_of_deriv_eq_zero (fun y => (vertical_analytic ha x y).differentiableAt) he
  have h := hR (show Complex.mk x (R+1) ∈ {z | overlap A (Complex.mk x t) ≤ overlap A z}
    from (hc t (R+1)).le)
  rw [mem_closedBall_zero_iff] at h
  have h' : R+1 ≤ ‖Complex.mk x (R+1)‖ := Complex.im_le_norm (Complex.mk x (R+1))
  linarith

theorem distribution_ac (ha : Differentiable ℂ A)
    (hk : ∀ x, 0 < x → IsCompact {z | x ≤ overlap A z}) {w : ℂ} (hw : A w ≠ 0) :
    area.map (overlap A) ≪ volume := by
  have hc : Continuous (overlap A) := by unfold overlap; have h := ha.continuous; fun_prop
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hn
  have hm : MeasurableSet {p : ℝ × ℝ | overlap A (Complex.mk p.1 p.2) ∉ s} :=
    (hc.measurable.comp Complex.measurableEquivRealProd.symm.measurable) hs.compl
  have he : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), overlap A (Complex.mk p.1 p.2) ∉ s := by
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
    exact ae_of_all _ fun x => real_preimage_null (vertical_analytic ha x)
      (vertical_nonconstant ha hk hw x) hn
  have hh : ∀ᵐ z ∂(volume : Measure ℂ), overlap A z ∉ s :=
    Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae he
  rw [ae_iff] at hh
  simp only [not_not] at hh
  rw [Measure.map_apply hc.measurable hs,area,Measure.smul_apply]
  change _ * volume {z | overlap A z ∈ s} = 0
  rw [hh,mul_zero]

end Strichartz.Free.Gauss.Line.Fock
