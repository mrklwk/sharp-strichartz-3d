module

public import Strichartz.WeightedLowTime
import all Strichartz.WeightedLowTime

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The squared weighted spatial moment of an actual finite angular
wave is exactly the sum of its radial tensor-block moments. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
open ProductL2
variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

def angularWave (S : Finset ℕ) (l : ℕ) (s : Fin 2) (c : ℕ → ℂ) (a : ℂ) (t : ℝ) : PlaneH :=
  angularFinite w S l s (fun n => OscTime.ρ a t^n*c n)

theorem fiberBlock_phase (S : Finset ℕ) (H l : ℕ) (s : Fin 2) (c : ℕ → ℂ)
    (a : ℂ) (t : ℝ) :
    fiberBlock w S H l s (fun n => OscTime.ρ a t^n*c n)=
      OscTime.ρ a t^H • fiberBlock w S H l s c := by
  unfold fiberBlock
  rw [smul_sum]
  apply sum_congr rfl
  intro p hp
  have he := (mem_filter.mp hp).2
  rw [smul_smul]
  congr 1
  rw [←he,pow_add]
  ring

theorem angular_wave_tensor (S : Finset ℕ) (l : ℕ) (s : Fin 2) (c : ℕ → ℂ)
    (a : ℂ) (t : ℝ) :
    tensor (angularWave w S l s c a t) (angularWave w S l s c a t)=
      phaseWave (energySet S) (fun H => fiberBlock w S H l s c) a t := by
  rw [angularWave,tensor_square_fibers]
  simp only [phaseWave,fiberBlock_phase]

theorem gaussian_inner_self_real (u : PlaneH) : (⟪u,gaussianAct u⟫_ℂ).im=0 := by
  have he : conj (⟪u,gaussianAct u⟫_ℂ)=⟪u,gaussianAct u⟫_ℂ := by
    rw [inner_conj_symm,gaussianAct,_root_.smul_apply,
      inner_smul_left,inner_smul_right,gaussianWeight.act_inner]
    simp only [map_div₀,map_ofNat]
  have hi := congrArg Complex.im he
  simp only [Complex.conj_im] at hi
  linarith

theorem gaussian_square_tensor (u : PlaneH) :
    (⟪u,gaussianAct u⟫_ℂ).re^2=
      (⟪tensor u u,gaussianPairAct (tensor u u)⟫_ℂ).re := by
  rw [gaussian_tensor_inner,Complex.mul_re,gaussian_inner_self_real]
  ring

theorem angular_second_moment (S : Finset ℕ) (l : ℕ) (s : Fin 2) (c : ℕ → ℂ)
    {a : ℂ} (ha : 0<a.re) :
    (∫ t : ℝ,OscTime.μ a t*(⟪angularWave w S l s c a t,
      gaussianAct (angularWave w S l s c a t)⟫_ℂ).re^2)=
      ∑ H ∈ energySet S,(⟪fiberBlock w S H l s c,
        gaussianPairAct (fiberBlock w S H l s c)⟫_ℂ).re := by
  simp_rw [gaussian_square_tensor,angular_wave_tensor]
  exact phase_real_integral (energySet S) (fun H => fiberBlock w S H l s c) gaussianPairAct ha

theorem angular_second_integrable (S : Finset ℕ) (l : ℕ) (s : Fin 2) (c : ℕ → ℂ)
    {a : ℂ} (ha : 0<a.re) :
    Integrable (fun t : ℝ => OscTime.μ a t*(⟪angularWave w S l s c a t,
      gaussianAct (angularWave w S l s c a t)⟫_ℂ).re^2) := by
  have hi := (phase_inner_integrable (energySet S) (fun H => fiberBlock w S H l s c)
    gaussianPairAct ha).re
  apply hi.congr
  filter_upwards with t
  change ((OscTime.μ a t:ℂ)*
    ⟪phaseWave (energySet S) (fun H => fiberBlock w S H l s c) a t,
      gaussianPairAct (phaseWave (energySet S) (fun H => fiberBlock w S H l s c) a t)⟫_ℂ).re=_
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← angular_wave_tensor,← gaussian_square_tensor]

theorem angular_second_bound (hc₀ : w.c=0) (hd₀ : w.d=0)
    (S : Finset ℕ) (l : ℕ) (s : Fin 2) (hs : ¬(l=0 ∧ s=1))
    (c : ℕ → ℂ) (hc : ∀ n,2*n+l≤2 → c n=0)
    (hhigh : ∀ H,21≤2*H+2*l →
      (⟪tensorBlock w H l s (squareCoeff S H c),
        gaussianPairAct (tensorBlock w H l s (squareCoeff S H c))⟫_ℂ).re≤
          (3/10:ℝ)*‖tensorBlock w H l s (squareCoeff S H c)‖^2)
    {a : ℂ} (ha : 0<a.re) :
    (∫ t : ℝ,OscTime.μ a t*(⟪angularWave w S l s c a t,
      gaussianAct (angularWave w S l s c a t)⟫_ℂ).re^2)≤
        (3/10:ℝ)*(∑ i ∈ S,‖c i‖^2)^2 := by
  rw [angular_second_moment w S l s c ha,← fiber_norm_total w S l s hs c hc,mul_sum]
  apply sum_le_sum
  intro H hH
  rw [fiberBlock_eq w S H l s c hc]
  by_cases hlow : 2*H+2*l≤20
  · exact (actual_tensor_block_bound w hc₀ hd₀ hlow s hs _).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (29/100:ℝ)≤3/10) (sq_nonneg _))
  · exact hhigh H (by omega)

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
