module

public import Strichartz.SharpGaussVariation
import all Strichartz.SharpGaussVariation
public import Strichartz.SharpGaussTilt
import all Strichartz.SharpGaussTilt
public import Strichartz.SharpGaussStep
import all Strichartz.SharpGaussStep
public import Strichartz.SharpGaussDiffLimit
import all Strichartz.SharpGaussDiffLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Second variation at the closest Gaussian in physical coordinates

Opposite tilts cancel the first variation. The comparison with each
unnormalized packet makes it unnecessary to differentiate a normalizing
factor. Multiplying the statistic by a phase recovers the complex bound.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Gauss
variable {f g : H} {c s : ℝ}

theorem Closest.real_hessian (a : Closest f g c s) {T : R3 → ℂ} (hT : Measurable T)
    (ht : Tilt g T) {r : ℝ} (hr : 0 < r) (he : Envelope g T r) :
    (∫ x, ⟪res f g c x,g x⟫_ℂ * (T x)^2).re ≤ ∫ x, ‖g x‖^2 * ‖T x‖^2 := by
  have hm : Envelope g (fun x => -T x) r := by simpa only [Envelope,norm_neg] using he
  have hp := he.tendstoE hr hT
  have hn := hm.tendstoE hr hT.neg
  simp only [norm_neg] at hn
  have hd := (Complex.continuous_re.tendsto _).comp (he.tendstoD hr hT (res f g c))
  have hv : Tendsto (fun t : ℝ => -t) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have hv' := hv.eventually ht
  suffices 2 * (∫ x, ⟪res f g c x,g x⟫_ℂ * (T x)^2).re ≤
      (∫ x, ‖g x‖^2 * ‖T x‖^2) + (∫ x, ‖g x‖^2 * ‖T x‖^2) by linarith only [this]
  refine le_of_tendsto_of_tendsto (hd.const_mul 2) (hp.add hn) ?_
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,hv',self_mem_nhdsWithin] with t hv hw ht'
  obtain ⟨v,hv₁,hv₂⟩ := hv
  obtain ⟨w,hw₁,hw₂⟩ := hw
  have hw₃ : ∀ᵐ x ∂volume, w x = g x * Complex.exp (↑t*(-T x)) := by
    simpa only [Complex.ofReal_neg,neg_mul,mul_neg] using hw₂
  have htn : t ≠ 0 := ht'
  change 2 * (∫ x, ⟪res f g c x,g x⟫_ℂ * D t (T x)).re ≤
    (∫ x, ‖g x‖^2 * ‖E t (T x)‖^2) + ∫ x, ‖g x‖^2 * ‖E t (-T x)‖^2
  rw [stepD hv₂ hw₃ htn,stepE hv₂,stepE (T := fun x => -T x) hw₃,
    Complex.div_ofReal_re,Complex.add_re,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg t)
  unfold res
  linarith only [a.variation hv₁,a.variation hw₁]

private theorem half_phase (z : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ w^2*z = ↑‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  let w := ((↑‖z‖:ℂ)/z)^(1/2:ℂ)
  have he : w^2 = (↑‖z‖:ℂ)/z := by
    unfold w
    rw [← Complex.cpow_mul_nat, show (1/2:ℂ)*↑(2:ℕ) = 1 by norm_num,Complex.cpow_one]
  have hh : ‖w‖^2 = 1 := by
    rw [← norm_pow,he,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]
  exact ⟨w,by nlinarith [norm_nonneg w],by rw [he,div_mul_cancel₀ _ h]⟩

theorem Closest.hessian (a : Closest f g c s) (A B : ℂ) (L : R3 →L[ℝ] ℂ) :
    ‖∫ x, ⟪res f g c x,g x⟫_ℂ * (A * (↑‖x‖:ℂ)^2 + L x + B)^2‖ ≤
      ∫ x, ‖g x‖^2 * ‖A * (↑‖x‖:ℂ)^2 + L x + B‖^2 := by
  let T (x : R3) := A * (↑‖x‖:ℂ)^2 + L x + B
  let z := ∫ x, ⟪res f g c x,g x⟫_ℂ * (T x)^2
  obtain ⟨w,hw,he⟩ := half_phase z
  let L' := w • L
  have ht : (fun x => w*T x) = (fun x => (w*A) * (↑‖x‖:ℂ)^2 + L' x + w*B) := by
    funext x
    simp [L',T,mul_add,mul_assoc]
  have hu : Tilt g (fun x => w*T x) := by rw [ht]; exact tilt_poly a.gauss (w*A) (w*B) L'
  obtain ⟨r,hr,hm⟩ := tilt_exp a.gauss (w*A) (w*B) L'
  have hn : Envelope g (fun x => w*T x) r := by rw [ht]; exact hm
  have hp := a.real_hessian (by rw [ht]; fun_prop) hu hr hn
  have hi : (∫ x, ⟪res f g c x,g x⟫_ℂ * (w*T x)^2) = ↑‖z‖ := by
    rw [← he]
    unfold z
    refine Eq.trans ?_ (integral_const_mul (μ := (volume : Measure R3)) (w^2) (fun x => ⟪res f g c x,g x⟫_ℂ * T x^2))
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [hi,Complex.ofReal_re] at hp
  simpa only [norm_mul,hw,one_mul] using hp

end Strichartz.Free.Gauss
