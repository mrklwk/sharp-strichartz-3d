module

public import Strichartz.SharpGaussTangentCalc
import all Strichartz.SharpGaussTangentCalc
public import Strichartz.SharpGaussTangentTilt
import all Strichartz.SharpGaussTangentTilt

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Orthogonality at a closest Gaussian

An exponential tilt by a real statistic yields both a real variation and
a modulation. The result applies in the original coordinates to every
linear functional and to the squared radius. The pairing can have any
phase and no assumption on the norm of the tested input is needed.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
variable {f g : H} {T : R3 → ℝ}

private def paired (f g : H) (T : R3 → ℝ) (z : ℂ) :=
  ∫ x, ⟪f x,g x⟫_ℂ * Complex.exp (z * ↑(T x))

private theorem paired_zero (f g : H) (T : R3 → ℝ) :
    paired f g T 0 = ⟪f,g⟫_ℂ := by
  rw [paired,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  rw [zero_mul,Complex.exp_zero,mul_one]

private theorem paired_deriv (f : H) (ht : Tiltable g T) (hT : Measurable T) :
    Integrable (fun x => ⟪f x,g x⟫_ℂ * ↑(T x)) ∧
    HasDerivAt (paired f g T) (∫ x, ⟪f x,g x⟫_ℂ * ↑(T x)) 0 := by
  refine exp_derivative hT ?_
  filter_upwards [ht] with z hz
  obtain ⟨v,_,hv⟩ := hz
  refine (L2.integrable_inner (𝕜 := ℂ) f v).congr ?_
  filter_upwards [hv] with x hx
  rw [hx,RCLike.inner_apply',RCLike.inner_apply',mul_assoc]

private theorem paired_le (ht : Tiltable g T)
    (hf : ∀ h : H, Gaussian h → ‖⟪f,h⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖) :
    ∀ᶠ z in 𝓝 (0:ℂ), ‖paired f g T z‖^2 ≤
      ‖paired f g T 0‖^2 * (paired g g T ↑(2*z.re)).re := by
  filter_upwards [ht] with z hz
  obtain ⟨v,he,hv⟩ := hz
  have hp : paired f g T z = ⟪f,v⟫_ℂ := by
    rw [paired,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx,RCLike.inner_apply',RCLike.inner_apply',mul_assoc]
  have hq : paired g g T ↑(2*z.re) = ⟪v,v⟫_ℂ := by
    rw [paired,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    have h : (↑(2*z.re) : ℂ) = conj z + z := by
      apply Complex.ext <;> simp
      ring
    rw [hx,RCLike.inner_apply',RCLike.inner_apply',map_mul,← Complex.exp_conj,
      map_mul,Complex.conj_ofReal,h,add_mul,Complex.exp_add]
    ring
  have hi : (⟪v,v⟫_ℂ).re = ‖v‖^2 :=
    (@InnerProductSpace.norm_sq_eq_re_inner ℂ H _ _ _ v).symm
  rw [hp,hq,paired_zero,hi]
  exact maximal_exponential hf he

theorem tangent (hg : Gaussian g)
    (hf : ∀ h : H, Gaussian h → ‖⟪f,h⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖)
    (ht : Tiltable g T) (hT : Measurable T) :
    Integrable (fun x => ⟪f x,g x⟫_ℂ * ↑(T x)) ∧
    (∫ x, ⟪f x,g x⟫_ℂ * ↑(T x)) = ⟪f,g⟫_ℂ * ↑(∫ x, ‖g x‖^2 * T x) := by
  obtain ⟨hf₁,hf₂⟩ := paired_deriv f ht hT
  obtain ⟨hg₁,hg₂⟩ := paired_deriv g ht hT
  have h₀ : paired g g T 0 = 1 := by
    simp [paired_zero,inner_self_eq_norm_sq_to_K,hg.unit]
  have hb : (∫ x, ⟪g x,g x⟫_ℂ * ↑(T x)).re = ∫ x, ‖g x‖^2 * T x := by
    refine (integral_re hg₁).symm.trans (integral_congr_ae ?_)
    filter_upwards with x
    change (⟪g x,g x⟫_ℂ * ↑(T x)).re = _
    rw [Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re]
    congr 1
    exact (@InnerProductSpace.norm_sq_eq_re_inner ℂ ℂ _ _ _ (g x)).symm
  have he := normalized_stationary hf₂ hg₂ h₀ (paired_le ht hf)
  rw [paired_zero,hb] at he
  exact ⟨hf₁,he⟩

theorem tangent_linear (hg : Gaussian g)
    (hf : ∀ h : H, Gaussian h → ‖⟪f,h⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖) (L : R3 →L[ℝ] ℝ) :
    Integrable (fun x => ⟪f x,g x⟫_ℂ * ↑(L x)) ∧
    (∫ x, ⟪f x,g x⟫_ℂ * ↑(L x)) = ⟪f,g⟫_ℂ * ↑(∫ x, ‖g x‖^2 * L x) := by
  have ht : Tiltable g L := by simpa only [zero_mul,zero_add] using tiltable hg 0 L
  exact tangent hg hf ht L.continuous.measurable

theorem tangent_radius (hg : Gaussian g)
    (hf : ∀ h : H, Gaussian h → ‖⟪f,h⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖) :
    Integrable (fun x => ⟪f x,g x⟫_ℂ * ↑(‖x‖^2)) ∧
    (∫ x, ⟪f x,g x⟫_ℂ * ↑(‖x‖^2)) = ⟪f,g⟫_ℂ * ↑(∫ x, ‖g x‖^2 * ‖x‖^2) := by
  have ht : Tiltable g (fun x => ‖x‖^2) := by
    simpa only [one_mul,_root_.zero_apply,add_zero] using tiltable hg 1 0
  exact tangent hg hf ht (by fun_prop)

end Strichartz.Free.Gauss
