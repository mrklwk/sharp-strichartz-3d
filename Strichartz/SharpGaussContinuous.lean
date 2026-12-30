module

public import Strichartz.SharpGaussDominated
import all Strichartz.SharpGaussDominated
public import Strichartz.SharpGaussIntegrable
import all Strichartz.SharpGaussIntegrable
public import Strichartz.SharpGaussMoments
import all Strichartz.SharpGaussMoments

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Passing Gaussian moment identities to L² limits -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Strichartz.Free.Gauss
open Lens Variational

private theorem subseq_U {v : ℕ → H} {f : H} (hv : Tendsto v atTop (𝓝 f)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ p ∂volume, Tendsto (fun n => U (v (k n)) p) atTop (𝓝 (U f p)) := by
  haveI : Fact (1 ≤ ENNReal.ofReal (10/3:ℝ)) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
  have ht : Tendsto (fun n => sol (v n)) atTop (𝓝 (sol f)) := (continuous_sol.tendsto f).comp hv
  obtain ⟨k,hk,hl⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [hl,(mem f).coeFn_toLp,ae_all_iff.mpr (fun n => (mem (v n)).coeFn_toLp)]
    with p hp he he'
  rw [← he]
  exact hp.congr' (.of_forall fun n => he' (k n))

set_option maxHeartbeats 1500000 in
theorem continuous_moment (g : H) (c : ℝ) {φ : ℂ → ℝ} (hm : Continuous φ)
    (h : ∀ z : ℂ, |φ z| ≤ 1 + ‖z‖^3) :
    Continuous (fun f : H => ∫ p, density (U g p) * φ (rel f g c p)) := by
  let B (f : H) (p : Domain) := 2*density (U g p) + density (U (c • f - g) p)
  let F (f : H) (p : Domain) := density (U g p) * φ (rel f g c p)
  have hi (f : H) : Integrable (B f) := ((finite g).const_mul (2:ℝ)).add (finite (c • f-g))
  have hu (f : H) : ∀ᵐ p ∂volume, ‖F f p‖ ≤ B f p := by
    have hu := linear_U c (-1) f g
    rw [neg_one_smul,← sub_eq_add_neg] at hu
    filter_upwards [hu] with p hp
    change ‖density (U g p) * φ (rel f g c p)‖ ≤
      2 * density (U g p) + density (U (c • f - g) p)
    by_cases hg : U g p = 0
    · have h0 : density (U g p) = 0 := by
        rw [hg,density,norm_zero,Real.zero_rpow (by norm_num)]
      rw [h0,zero_mul,norm_zero,mul_zero,zero_add]
      unfold density
      positivity
    have he : rel f g c p * U g p = U (c • f - g) p := by
      rw [hp,rel,sub_mul,div_mul_cancel₀ _ hg,one_mul]
      erw [Complex.real_smul,neg_one_smul ℝ (U g p),sub_eq_add_neg]
    have hd : 0 ≤ density (U g p) := by unfold density; positivity
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hd,← he]
    exact (mul_le_mul_of_nonneg_left (h _) hd).trans (weighted_bound _ _)
  have hI : Continuous (fun f => ∫ p, B f p) := by
    have he (f : H) : (∫ p, B f p) = 2*J g + J (c • f - g) := by
      unfold B
      rw [integral_add ((finite g).const_mul (2:ℝ)) (finite (c • f-g)),integral_const_mul]
      rfl
    simp_rw [he]
    have hmap : Continuous (fun f : H => c • f - g) := by fun_prop
    exact continuous_const.add (continuous_J.comp hmap)
  apply continuous_iff_seqContinuous.mpr
  intro u f hf
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨k,hk,hl⟩ := subseq_U (hf.comp hns)
  let v : ℕ → H := fun n => u (ns (k n))
  have hv : Tendsto v atTop (𝓝 f) := (hf.comp hns).comp hk.tendsto_atTop
  have hw : Tendsto (fun n => c • v n - g) atTop (𝓝 (c • f - g)) :=
    (hv.const_smul c).sub_const g
  obtain ⟨j,hj,hw'⟩ := subseq_U hw
  let w := v ∘ j
  have hF (x : H) : Integrable (F x) := weighted_integrable x g c hm.measurable h
  refine ⟨k ∘ j,variable_bound (F := fun n => F (w n)) (B := fun n => B (w n))
    (fun n => hF _) (hF f) (fun n => hi _) (hi f) (fun n => hu _) (hu f) ?_ ?_
      ((hI.tendsto f).comp (hv.comp hj.tendsto_atTop))⟩
  · filter_upwards [hl] with p hp
    have ht : Tendsto (fun n => U (w n) p) atTop (𝓝 (U f p)) := hp.comp hj.tendsto_atTop
    have hc : Continuous (fun z : ℂ => density (U g p) * φ ((c:ℂ)*z / U g p - 1)) := by
      simp only [div_eq_mul_inv]
      fun_prop
    exact (hc.tendsto _).comp ht
  · filter_upwards [hw'] with p hp
    have hc : Continuous (fun z : ℂ => 2*density (U g p) + density z) := by
      unfold density
      fun_prop (disch := norm_num)
    exact (hc.tendsto _).comp hp

theorem continuous_purePower (g : H) (c : ℝ) {k : ℕ} (hk : k ≤ 3) :
    Continuous (fun f => purePower f g c k) := by
  refine continuous_moment g c (φ := fun z => (z^k).re) (by fun_prop) fun z => ?_
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_pow]; exact power_bound z hk)

end Strichartz.Free.Gauss
