module

public import Strichartz.WeightedLowFibers
import all Strichartz.WeightedLowFibers
public import Strichartz.OscTime
import all Strichartz.OscTime

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact time orthogonality for finite Hilbert-valued radial blocks. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def phaseWave (S : Finset ℕ) (v : ℕ → E) (a : ℂ) (t : ℝ) : E :=
  ∑ H ∈ S,OscTime.ρ a t^H • v H

theorem phase_pair_integrable {a : ℂ} (ha : 0<a.re) (H K : ℕ) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ)*
      (conj (OscTime.ρ a t)^H*OscTime.ρ a t^K)) := by
  have hρ := OscTime.ρ_cont ha
  have hμ := OscTime.μ_cont ha
  refine (OscTime.μ_integrable ha).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with t
  simp [norm_mul,norm_pow,OscTime.ρ_norm ha,Real.norm_of_nonneg (OscTime.μ_pos ha t).le]

theorem phase_inner (S : Finset ℕ) (v : ℕ → E) (L : E →L[ℂ] E) (a : ℂ) (t : ℝ) :
    ⟪phaseWave S v a t,L (phaseWave S v a t)⟫_ℂ=
      ∑ H ∈ S,∑ K ∈ S,(conj (OscTime.ρ a t)^H*OscTime.ρ a t^K)*⟪v H,L (v K)⟫_ℂ := by
  unfold phaseWave
  rw [sum_inner]
  simp only [map_sum,map_smul,inner_sum,inner_smul_left,inner_smul_right,map_pow]
  apply sum_congr rfl
  intro H hH
  apply sum_congr rfl
  intro K hK
  ring

theorem phase_weighted_expand (S : Finset ℕ) (v : ℕ → E) (L : E →L[ℂ] E) (a : ℂ) (t : ℝ) :
    (OscTime.μ a t:ℂ)*⟪phaseWave S v a t,L (phaseWave S v a t)⟫_ℂ=
      ∑ H ∈ S,∑ K ∈ S,((OscTime.μ a t:ℂ)*
        (conj (OscTime.ρ a t)^H*OscTime.ρ a t^K))*⟪v H,L (v K)⟫_ℂ := by
  rw [phase_inner,mul_sum]
  apply sum_congr rfl
  intro H hH
  rw [mul_sum]
  apply sum_congr rfl
  intro K hK
  ring

theorem phase_inner_integrable (S : Finset ℕ) (v : ℕ → E) (L : E →L[ℂ] E)
    {a : ℂ} (ha : 0<a.re) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ)*⟪phaseWave S v a t,L (phaseWave S v a t)⟫_ℂ) := by
  simp_rw [phase_weighted_expand]
  exact integrable_finsetSum _ fun H _ =>
    integrable_finsetSum _ fun K _ => (phase_pair_integrable ha H K).mul_const _

theorem phase_inner_integral (S : Finset ℕ) (v : ℕ → E) (L : E →L[ℂ] E)
    {a : ℂ} (ha : 0<a.re) :
    (∫ t : ℝ,(OscTime.μ a t:ℂ)*⟪phaseWave S v a t,L (phaseWave S v a t)⟫_ℂ)=
      ∑ H ∈ S,⟪v H,L (v H)⟫_ℂ := by
  simp_rw [phase_weighted_expand]
  rw [integral_finsetSum _ (fun H _ =>
    integrable_finsetSum _ (fun K _ => (phase_pair_integrable ha H K).mul_const _))]
  apply sum_congr rfl
  intro H hH
  rw [integral_finsetSum _ (fun K _ => (phase_pair_integrable ha H K).mul_const _)]
  have he (K : ℕ) :
      (∫ t : ℝ,((OscTime.μ a t:ℂ)*(conj (OscTime.ρ a t)^H*OscTime.ρ a t^K))*
        ⟪v H,L (v K)⟫_ℂ)=(if K=H then 1 else 0)*⟪v H,L (v K)⟫_ℂ := by
    erw [integral_mul_const]
    simp_rw [mul_comm (conj (OscTime.ρ a _)^H)]
    erw [OscTime.moment ha K H]
  simp_rw [he]
  simp [hH]

theorem phase_real_integral (S : Finset ℕ) (v : ℕ → E) (L : E →L[ℂ] E)
    {a : ℂ} (ha : 0<a.re) :
    (∫ t : ℝ,OscTime.μ a t*(⟪phaseWave S v a t,L (phaseWave S v a t)⟫_ℂ).re)=
      ∑ H ∈ S,(⟪v H,L (v H)⟫_ℂ).re := by
  calc
    _ = ∫ t : ℝ,((OscTime.μ a t:ℂ)*⟪phaseWave S v a t,L (phaseWave S v a t)⟫_ℂ).re := by
      apply integral_congr_ae
      filter_upwards with t
      simp
    _ = (∫ t : ℝ,(OscTime.μ a t:ℂ)*⟪phaseWave S v a t,L (phaseWave S v a t)⟫_ℂ).re :=
      Complex.reCLM.integral_comp_comm (phase_inner_integrable S v L ha)
    _ = _ := by rw [phase_inner_integral S v L ha,Complex.re_sum]

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
