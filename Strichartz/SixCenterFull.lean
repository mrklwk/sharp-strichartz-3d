module

public import Strichartz.SixCenterDensity
import all Strichartz.SixCenterDensity
public import Strichartz.SixRadialMeas
import all Strichartz.SixRadialMeas

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The full continuous frame on center and relative coordinates

For `k = n+3`, integrating over both center shifts and the two Gaussian
parameters gives the same frame bound `1/(k²(k−2))` for each of the
four windows. The frequency variable here is the physical modulation
frequency divided by `2π`. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Six
open ProductL2 Radial

theorem nu_positive : ∀ᵐ q ∂nu, 0 < q.1.1 :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (Measure.quasiMeasurePreserving_fst.ae Radial.positive_ae)

theorem test_measurable (n : ℕ) (i : Fin 4) :
    StronglyMeasurable (fun q : Params => test n q.1 q.2 i) := by
  let k := (n:ℝ)+3
  have hs : Measurable (fun q : Params => (q.1,√k • q.2)) := by
    apply measurable_fst.prodMk
    exact (measurable_const_smul (√k) : Measurable (fun p : PhaseSpace => √k • p)).comp
      measurable_snd
  have ht (j : Fin 4) (A B : ℝ) : StronglyMeasurable (fun q : Params =>
      tensor (family q.1 (√k • q.2) j) (Radial.packet n A B q.1.1 q.1.2)) := by
    have hw : StronglyMeasurable (fun q : Params => family q.1 (√k • q.2) j) := by
      simpa only [Function.comp_def] using (family_measurable j).comp_measurable hs
    have hr : StronglyMeasurable (fun q : Params => Radial.packet n A B q.1.1 q.1.2) :=
      (packet_measurable n A B).comp_measurable measurable_fst
    exact (continuous_tensor volume halfLine).comp_stronglyMeasurable (hw.prodMk hr)
  by_cases hi : i = 3
  · simp only [test,if_pos hi]
    exact ((ht 3 1 0).add (ht 0 (n+2) (-1))).const_smul (↑√k:ℂ)⁻¹
  · simp only [test,if_neg hi]
    exact ht i 1 0

variable (n : ℕ) (F : Full) (i : Fin 4)

private theorem weighted_integral :
    Integrable (weighted n F i) (parameters.prod volume) ∧
    (∫ q, weighted n F i q ∂parameters.prod volume) =
      ‖F‖^2 / (((n:ℝ)+3)^2*(n+1)) := by
  have hm : Measurable (weighted n F i) :=
    (((test_measurable n i).inner (stronglyMeasurable_const (b := F))).measurable.norm.pow_const
      2).div (measurable_const.mul (measurable_fst.fst.pow_const 2))
  have he : (fun t => ∫ p, weighted n F i (t,p)) =ᵐ[parameters] afterCenter n F i :=
    Radial.positive_ae.mono fun t ht => (test_vertical n F i ht).2
  obtain ⟨ha,ea⟩ := afterCenter_integral n F i
  have hnn (q : Params) : 0 ≤ weighted n F i q := by unfold weighted; positivity
  have hi : Integrable (weighted n F i) (parameters.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Radial.positive_ae.mono (fun t ht => (test_vertical n F i ht).1),?_⟩
    simp only [Real.norm_of_nonneg (hnn _)]
    exact ha.congr he.symm
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi,integral_congr_ae he,ea]

theorem test_frame :
    Integrable (fun q => ‖⟪test n q.1 q.2 i,F⟫_ℂ‖^2) nu ∧
    (∫ q, ‖⟪test n q.1 q.2 i,F⟫_ℂ‖^2 ∂nu) = ‖F‖^2 / (((n:ℝ)+3)^2*(n+1)) := by
  have hn (q : Params) : 0 ≤ 1/(4*π*q.1.1^2) := by positivity
  rw [nu,integrable_withDensity_iff (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_comm (1 / _ : ℝ)]
  simp only [one_div,← div_eq_mul_inv]
  exact weighted_integral n F i

end Strichartz.Free.Six
