module

public import Strichartz.SharpGaussHeights
import all Strichartz.SharpGaussHeights
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all Mathlib.MeasureTheory.Integral.DominatedConvergence

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Joint norm continuity of the normalized Gaussian family

Near a fixed parameter, the frequency profiles have uniformly bounded
height. Their inner products with the limiting profile therefore converge
by dominated convergence using just the integrability of that profile.
Since the packets are normalized, convergence against this one vector
suffices for convergence in norm.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Gauss

abbrev Params := ℝ × ℝ × R3 × R3 × ℂ

def build (z : Params) : H :=
  if ha : 0 < z.1 then wave ha z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 else 0

private def goodParams := {z : Params | 0 < z.1 ∧ ‖z.2.2.2.2‖ = 1}

private def spectrum (z : Params) : R3 → ℂ :=
  freqMove z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (baseFreq z.2.1)

private def peak (z : Params) : ℝ := z.1^(3/2:ℝ)/z.1^3 * ‖factor‖

private theorem peak_cont {x : Params} (hx : 0 < x.1) : ContinuousAt peak x := by
  unfold peak
  fun_prop (disch := positivity)

private theorem spectrum_cont {x : Params} (hx : 0 < x.1) (ξ : R3) :
    ContinuousAt (fun z => spectrum z ξ) x := by
  simp only [spectrum,freqMove,carrier,baseFreq,packet,width]
  fun_prop (disch := first | exact hx.ne' | exact Or.inl hx.ne' |
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 hx.ne'))

private theorem spectrum_int {z : Params} (hz : z ∈ goodParams) :
    Integrable (spectrum z) :=
  freqMove_integrable (baseFreq_integrable _) hz.1 _ _ _

private theorem spectrum_bound {z : Params} (hz : z ∈ goodParams) (ξ : R3) :
    ‖spectrum z ξ‖ ≤ peak z := by
  have ha := hz.1
  rw [spectrum,freq_norm ha _ _ _ hz.2,← mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private theorem spectrum_ae {z : Params} (hz : z ∈ goodParams) :
    ⇑(fourier (build z)) =ᵐ[volume] spectrum z := by
  rw [build,dif_pos hz.1]
  exact wave_fourier _ _ _ _ _

private theorem pair_formula {z x : Params} (hz : z ∈ goodParams) (hx : x ∈ goodParams) :
    ⟪build z,build x⟫_ℂ = ∫ ξ, ⟪spectrum z ξ,spectrum x ξ⟫_ℂ := by
  rw [← fourier.inner_map_map,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spectrum_ae hz,spectrum_ae hx] with ξ hξ hξ'
  rw [hξ,hξ']

private theorem pair_tendsto {x : Params} (hx : x ∈ goodParams) :
    Tendsto (fun z => ⟪build z,build x⟫_ℂ) (𝓝[goodParams] x)
      (𝓝 ⟪build x,build x⟫_ℂ) := by
  let F := fun (z : Params) (ξ : R3) => ⟪spectrum z ξ,spectrum x ξ⟫_ℂ
  let M := peak x + 1
  have hM : ∀ᶠ z in 𝓝[goodParams] x, peak z < M :=
    (peak_cont hx.1).continuousWithinAt.eventually
      (gt_mem_nhds (show peak x < M from lt_add_one _))
  have hF : ∀ᶠ z in 𝓝[goodParams] x, AEStronglyMeasurable (F z) volume := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (spectrum_int hz).1.inner (spectrum_int hx).1
  have hbound : ∀ᶠ z in 𝓝[goodParams] x, ∀ᵐ ξ ∂volume, ‖F z ξ‖ ≤ M * ‖spectrum x ξ‖ := by
    filter_upwards [self_mem_nhdsWithin,hM] with z hz hm
    exact ae_of_all _ fun ξ => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((spectrum_bound hz ξ).trans hm.le) (norm_nonneg _))
  have hlim : ∀ᵐ ξ ∂volume, Tendsto (fun z => F z ξ) (𝓝[goodParams] x) (𝓝 (F x ξ)) := by
    exact ae_of_all _ fun ξ =>
      ((spectrum_cont hx.1 ξ).inner continuousAt_const).continuousWithinAt
  rw [pair_formula hx hx]
  refine (tendsto_integral_filter_of_dominated_convergence _ hF hbound
    ((spectrum_int hx).norm.const_mul M) hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (pair_formula hz hx).symm

theorem continuous_build : ContinuousOn build {z : Params | 0 < z.1 ∧ ‖z.2.2.2.2‖ = 1} := by
  intro x hx
  have hnorm {z : Params} (hz : z ∈ goodParams) : ‖build z‖ = 1 := by
    rw [build,dif_pos hz.1]
    exact (wave_gaussian _ _ _ _ hz.2).unit
  have ht := pair_tendsto hx
  have hh : Tendsto (fun z => 1 - 2 * (⟪build z,build x⟫_ℂ).re + 1)
      (𝓝[goodParams] x) (𝓝 0) := by
    have he := (((Complex.continuous_re.tendsto _).comp ht).const_mul (2:ℝ)).const_sub (1:ℝ)
    simpa [Function.comp_def,inner_self_eq_norm_sq_to_K,hnorm hx,show (1:ℝ)-2+1 = 0 by norm_num] using he.add_const 1
  have hs : Tendsto (fun z => ‖build z - build x‖^2) (𝓝[goodParams] x) (𝓝 0) := by
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [norm_sub_sq (𝕜 := ℂ),hnorm hz,hnorm hx,one_pow]
    rfl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [goodParams,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

end Strichartz.Free.Gauss
