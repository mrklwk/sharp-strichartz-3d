module

public import Strichartz.SharpGaussPacket
import all Strichartz.SharpGaussPacket
public import Strichartz.UniqueComplex
import all Strichartz.UniqueComplex

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Translates of a single normalized Gaussian have dense span

In frequency coordinates all translates have the same nonvanishing
amplitude up to characters. Orthogonality to them annihilates a finite
complex density. Fourier uniqueness and division by that amplitude
recover the squared norm of the vector.
-/
noncomputable section
open MeasureTheory Real Submodule
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss

theorem wave_dense {a : ℝ} (ha : 0 < a) (b : ℝ) (p : R3) {c : ℂ} (hc : ‖c‖ = 1) :
    (Submodule.span ℂ (Set.range (fun q : R3 => wave ha b p q c))).topologicalClosure = ⊤ := by
  let J := fun ξ : R3 => (2*π) • (a⁻¹ • (ξ-p))
  let I := fun x : R3 => a • ((2*π)⁻¹ • x) + p
  have hJ : Measurable J := by unfold J; fun_prop
  have hI : Measurable I := by unfold I; fun_prop
  have hinv (ξ : R3) : I (J ξ) = ξ := by
    unfold I J
    rw [inv_smul_smul₀ (by positivity : 2*π ≠ 0),smul_inv_smul₀ ha.ne',sub_add_cancel]
  let D := fourier (wave ha b p 0 c)
  have hD : ∀ᵐ ξ ∂volume, D ξ ≠ 0 := by
    have hc' : c ≠ 0 := norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)
    have hf : factor ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (amplitude_ne 0)
    filter_upwards [wave_fourier ha b p 0 c] with ξ hξ
    unfold D
    rw [hξ]
    dsimp only [freqMove,carrier,baseFreq,packet]
    exact mul_ne_zero (mul_ne_zero
      (div_ne_zero (mul_ne_zero hc' (Complex.ofReal_ne_zero.mpr (by positivity)))
        (Complex.ofReal_ne_zero.mpr (by positivity))) (Complex.exp_ne_zero _))
      (mul_ne_zero hf (Complex.exp_ne_zero _))
  have hchar (q : R3) :
      ∀ᵐ ξ ∂volume, fourier (wave ha b p q c) ξ = D ξ * collisionChar q (J ξ) := by
    filter_upwards [wave_fourier ha b p q c,wave_fourier ha b p 0 c] with ξ hξ hξ'
    unfold D J
    rw [hξ,hξ']
    simp only [freqMove,carrier,collisionChar,real_inner_smul_left,inner_zero_right,
      mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
    ring
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  let v := fourier f
  let g := fun ξ : R3 => conj (v ξ) * D ξ
  have hg : Integrable g := by
    simpa only [RCLike.inner_apply'] using (L2.integrable_inner (𝕜 := ℂ) v D)
  have hz (q : R3) : (∫ ξ, g ξ * collisionChar q (J ξ)) = 0 := by
    have ho : ⟪f,wave ha b p q c⟫_ℂ = 0 := by
      rw [inner_eq_zero_symm]
      exact (Submodule.mem_orthogonal _ f).mp hf _ (subset_closure (subset_span ⟨q,rfl⟩))
    rw [← fourier.inner_map_map,L2.inner_def] at ho
    refine Eq.trans (integral_congr_ae ?_) ho
    filter_upwards [hchar q] with ξ hξ
    rw [RCLike.inner_apply',hξ]
    exact mul_assoc _ _ _
  let F := fun x : R3 => v (I x) / D (I x)
  have hF : Measurable F :=
    ((Lp.stronglyMeasurable v).measurable.comp hI).div
      ((Lp.stronglyMeasurable D).measurable.comp hI)
  have he : (fun ξ => ⟪v ξ,v ξ⟫_ℂ) =ᵐ[volume] fun ξ => g ξ * F (J ξ) := by
    filter_upwards [hD] with ξ hξ
    unfold g F
    rw [hinv,RCLike.inner_apply',mul_assoc,mul_div_cancel₀ _ hξ]
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [← fourier.inner_map_map,L2.inner_def]
  exact (integral_congr_ae he).trans
    (complex_density_unique hJ hg hz hF ((L2.integrable_inner (𝕜 := ℂ) v v).congr he))

end Strichartz.Free.Gauss
