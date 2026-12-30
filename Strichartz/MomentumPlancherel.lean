module

public import Strichartz.MomentumWave
import all Strichartz.MomentumWave
public import Strichartz.MomentumLift
import all Strichartz.MomentumLift

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The projected moment theorem
J pushes the input measure to constant density c on an arbitrary measurable set.
The Fourier transform of the pushforward of f is computed without assuming
that the L² projection of f has already been shown integrable.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace FourierTransform SchwartzMap
namespace Strichartz.Free.Collision
variable {X E : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {J : X → E} {S : Set (Lp ℂ 2 μ)}
  {Ω : Set E} {c : ℝ}

theorem wave_lift (hc : 0 < c) (hs : MeasurableSet Ω)
    (h : MeasurePreserving J μ (shell volume Ω c)) (hS : Family μ J S)
    {f : Lp ℂ 2 μ} (hi : Integrable (⇑f) μ)
    {g : Lp ℂ 2 (shell volume Ω c)} (hg : ∀ᵐ x ∂μ, proj S f x = g (J x)) :
    wave J f =ᵐ[volume] ⇑(Lp.fourierTransformₗᵢ E ℂ ((c:ℂ) • density hc hs g)) := by
  apply wave_ae h.measurable hi
  intro φ
  exact lift_test hc hs h hS hg (𝓕 φ).continuous.measurable ((𝓕 φ).memLp 2 (by norm_num) volume)

theorem projected_moment (hc : 0 < c) (hs : MeasurableSet Ω)
    (h : MeasurePreserving J μ (shell volume Ω c)) (hS : Family μ J S)
    {f g : Lp ℂ 2 μ} (hf : Integrable (⇑f) μ) (hg : Integrable (⇑g) μ) :
    Integrable (fun y => star (wave J f y) * wave J g y) ∧
    (∫ y, star (wave J f y) * wave J g y) = (c:ℂ) * ⟪proj S f,proj S g⟫_ℂ := by
  obtain ⟨u,hu⟩ := hS.representation h f
  obtain ⟨v,hv⟩ := hS.representation h g
  let T := Lp.fourierTransformₗᵢ E ℂ
  let a := (c:ℂ) • density hc hs u
  let b := (c:ℂ) • density hc hs v
  have he : (fun y => star (wave J f y) * wave J g y) =ᵐ[volume]
      (fun y => ⟪T a y,T b y⟫_ℂ) := by
    filter_upwards [wave_lift hc hs h hS hf hu,wave_lift hc hs h hS hg hv] with y h₁ h₂
    change wave J f y = T a y at h₁
    change wave J g y = T b y at h₂
    simp [h₁,h₂,RCLike.inner_apply,mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (T a) (T b)).congr he.symm,?_⟩
  rw [integral_congr_ae he]
  change ⟪T a,T b⟫_ℂ = _
  rw [T.inner_map_map,lift_inner hc hs h hu hv]
  unfold a b
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  exact congrArg (fun z : ℂ => (c:ℂ) * z) Complex.real_smul.symm

end Strichartz.Free.Collision
