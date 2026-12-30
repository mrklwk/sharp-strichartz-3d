module

public import Strichartz.SharpGaussPureNorm
import all Strichartz.SharpGaussPureNorm
public import Strichartz.SharpGaussPureCircle
import all Strichartz.SharpGaussPureCircle
public import Strichartz.SharpGaussIntegrable
import all Strichartz.SharpGaussIntegrable
public import Strichartz.SharpGaussMoments
import all Strichartz.SharpGaussMoments

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Vanishing for a holomorphic extension with zero constant coefficient -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss
open Lens Variational

private theorem odd_integral {Q : Lens.Space → ℝ} (ho : ∀ x, Q (-x) = -Q x) :
    (∫ x, Q x) = 0 := by
  have h := dilate Q (by norm_num : (-1:ℝ) ≠ 0)
  simp only [neg_one_smul,ho,integral_neg] at h
  norm_num at h
  linarith only [h]

theorem disk_vanish {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)
    {P : Domain → ℝ} (hi : Integrable P) {F : Lens.Space → ℂ → ℂ}
    (hm : Measurable (fun z : ℝ × Lens.Space => F z.2 (diskPoint z.1)))
    (hd : ∀ x, Differentiable ℂ (F x)) (hp : ∀ x z, F (-x) z = F x (-z))
    (hz : ∀ x, F x 0 = 0)
    (he : ∀ θ ∈ window, ∀ᵐ x ∂(volume : Measure Lens.Space),
      P (back a b θ,x) = density (U (wave ha b p q γ) (back a b θ,x)) *
        (F ((a*cos θ) • x + cos θ • plain (drift a (back a b θ) p q)) (diskPoint θ)).re) :
    (∫ z, P z) = 0 := by
  let G := fun z : ℝ × Lens.Space => density (ground z.2) * (F z.2 (diskPoint z.1)).re
  have hG : Measurable G := by
    have hgr : Measurable ground := by unfold ground radiusSq; fun_prop
    exact ((hgr.comp measurable_snd).norm.pow_const _).mul (Complex.continuous_re.measurable.comp hm)
  obtain ⟨hGi,heq⟩ := lens_integral ha b hi hG
    (fun θ => cos θ • plain (drift a (back a b θ) p q)) (by
      intro θ hθ
      filter_upwards [he θ hθ,packet_norm ha b p q hγ hθ] with x hx hu
      rw [hx,pow_scale (mul_pos ha (cos_pos_of_mem_Ioo hθ)) hu,mul_assoc]
      )
  rw [heq,integral_prod_symm _ hGi]
  suffices (∫ x, ∫ θ in window, G (θ,x)) = 0 by rw [this,mul_zero]
  apply odd_integral
  intro x
  have hneg : ground (-x) = ground x := by simp [ground,radiusSq]
  simp only [G,hneg,hp,integral_const_mul]
  have h := half_mean_re (hd x)
  rw [hz,Complex.zero_re,mul_zero] at h
  linear_combination density (ground x) * h

end Strichartz.Free.Gauss
