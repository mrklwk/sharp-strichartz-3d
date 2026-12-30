module

public import Strichartz.MassSpace
import all Strichartz.MassSpace
public import Strichartz.SharpGaussDominated
import all Strichartz.SharpGaussDominated
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import all Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Continuity of the mixed spacetime integral. The sum of the two free
mass densities is an integrable majorant whose integral converges. Joint
continuity allows both factors to be approximated at once. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Strichartz.Free.Gauss.Signed
open Lens Variational

def cost (h G : H) := ∫ z, ‖Free.U h z‖^(4/3:ℝ) * ‖Free.U G z‖^2

private theorem cost_bound (x y : ℂ) :
    ‖‖x‖^(4/3:ℝ) * ‖y‖^2‖ ≤ density x + density y := by
  have h (z : ℂ) : ‖z‖^(4/3:ℝ) * ‖z‖^2 = density z := by
    rw [density,← Real.rpow_natCast,
      ← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num),
      show (4/3:ℝ)+(↑(2:ℕ):ℝ) = 10/3 by norm_num]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^(4/3:ℝ) * ‖y‖^2),← h x,← h y]
  rcases le_total ‖x‖ ‖y‖ with he|he
  · exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg x) he (by norm_num : (0:ℝ) ≤ 4/3))
      (sq_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) he 2)
      (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem cost_integrable (h G : H) :
    Integrable (fun z => ‖Free.U h z‖^(4/3:ℝ) * ‖Free.U G z‖^2) := by
  refine ((finite h).add (finite G)).mono' ?_ (.of_forall fun z => cost_bound _ _)
  exact (((measurable_U h).norm.pow_const (4/3:ℝ)).mul
    ((measurable_U G).norm.pow_const (2:ℕ))).aestronglyMeasurable

private theorem subseq_sol {v : ℕ → H} {f : H} (hv : Tendsto v atTop (𝓝 f)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ z ∂volume, Tendsto (fun i => Free.U (v (k i)) z) atTop (𝓝 (Free.U f z)) := by
  haveI : Fact (1 ≤ ENNReal.ofReal (10/3:ℝ)) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
  have ht : Tendsto (fun i => sol (v i)) atTop (𝓝 (sol f)) := (continuous_sol.tendsto f).comp hv
  obtain ⟨k,hk,hl⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [hl,(mem f).coeFn_toLp,ae_all_iff.mpr (fun i => (mem (v i)).coeFn_toLp)]
    with z hz he he'
  rw [← he]
  exact hz.congr' (.of_forall fun i => he' (k i))

private def major (h G : H) (z : ℝ × Lens.Space) :=
  density (Free.U h z) + density (Free.U G z)

private theorem major_integral (h G : H) : (∫ z, major h G z) = J h + J G := by
  unfold major
  rw [integral_add (finite h) (finite G)]
  rfl

theorem cost_tendsto {h G : H} {a b : ℕ → H}
    (ha : Tendsto a atTop (𝓝 h)) (hb : Tendsto b atTop (𝓝 G)) :
    Tendsto (fun i => cost (a i) (b i)) atTop (𝓝 (cost h G)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨k,hk,hu⟩ := subseq_sol (ha.comp hns)
  obtain ⟨j,hj,hv⟩ := subseq_sol ((hb.comp hns).comp hk.tendsto_atTop)
  let u := (a ∘ ns) ∘ (k ∘ j)
  let v := (b ∘ ns) ∘ (k ∘ j)
  have hboth := hk.tendsto_atTop.comp hj.tendsto_atTop
  have ht : Tendsto (fun i => ∫ z, major (u i) (v i) z) atTop (𝓝 (∫ z, major h G z)) := by
    simp_rw [major_integral]
    exact ((continuous_J.tendsto h).comp ((ha.comp hns).comp hboth)).add
      ((continuous_J.tendsto G).comp ((hb.comp hns).comp hboth))
  refine ⟨k ∘ j,variable_bound
    (F := fun i z => ‖Free.U (u i) z‖^(4/3:ℝ) * ‖Free.U (v i) z‖^2)
    (f := fun z => ‖Free.U h z‖^(4/3:ℝ) * ‖Free.U G z‖^2)
    (B := fun i => major (u i) (v i)) (b := major h G)
    (fun i => cost_integrable _ _) (cost_integrable h G)
    (fun i => (finite _).add (finite _)) ((finite h).add (finite G))
    (fun i => .of_forall fun z => cost_bound _ _) (.of_forall fun z => cost_bound _ _)
    ?_ ?_ ht⟩
  · filter_upwards [hu,hv] with z hx hy
    exact (((hx.comp hj.tendsto_atTop).norm.rpow_const
      (by right; norm_num : ‖Free.U h z‖ ≠ 0 ∨ (0:ℝ) ≤ 4/3))).mul (hy.norm.pow 2)
  · have hc : Continuous density := by
      unfold density
      exact continuous_id.norm.rpow_const fun _ => Or.inr (by norm_num)
    filter_upwards [hu,hv] with z hx hy
    exact ((hc.tendsto _).comp (hx.comp hj.tendsto_atTop)).add ((hc.tendsto _).comp hy)

theorem continuous_cost : Continuous (fun x : H × H => cost x.1 x.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  exact cost_tendsto ((continuous_fst.tendsto x).comp hu) ((continuous_snd.tendsto x).comp hu)

theorem cost_limit {h G : H} {a b : ℕ → H} {d : ℕ → ℝ} {D : ℝ}
    (ha : Tendsto a atTop (𝓝 h)) (hb : Tendsto b atTop (𝓝 G))
    (hd : Tendsto d atTop (𝓝 D)) (he : ∀ i, cost (a i) (b i) ≤ d i) :
    cost h G ≤ D :=
  le_of_tendsto_of_tendsto' (cost_tendsto ha hb) hd he

end Strichartz.Free.Gauss.Signed
