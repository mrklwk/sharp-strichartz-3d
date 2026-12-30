module

public import Strichartz.SharpGaussSpectrumIntegral
import all Strichartz.SharpGaussSpectrumIntegral
public import Strichartz.SharpGaussMoments
import all Strichartz.SharpGaussMoments

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The quadratic comparison for data admitting the spectral expansion

The weights below are the squared norms of the components of the
unnormalized residual, so their sum is s. The expansion itself is a
hypothesis of the last theorem.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss
open Lens

namespace Spectrum

theorem unit_integral (n l : ℕ) :
    (∫ x, radialMode n l x^2 ∂gammaLaw) = 1 := by
  have hs : gammaLaw ≪ volume.restrict (Set.Ioi 0) := withDensity_absolutelyContinuous _ _
  have hae : ∀ᵐ x ∂gammaLaw, 0 < x := (ae_restrict_mem measurableSet_Ioi).filter_mono hs.ae_le
  have h : (fun x => radialMode n l x^2) =ᵐ[gammaLaw] fun x =>
      x^l * lag (order l) n x * lag (order l) n x / normSq n l := by
    filter_upwards [hae] with x hx
    rw [radialMode_sq hx.le,sq,mul_assoc]
  rw [integral_congr_ae h,integral_div,(gamma_moments.orthogonal _ _ _).2,if_pos rfl,
    div_self (normSq_pos n l).ne']

theorem bound_attained :
    Allowed 2 0 ∧ (∫ x, radialMode 2 0 (3/5*x)^2 ∂gammaLaw) = 4656/10000 := by
  rw [scaled_integral,quartic_radial]
  exact ⟨by unfold Allowed;omega,rfl⟩

end Spectrum

open Spectrum

theorem second_of_spectrum {ι : Type*} {f g : H} {c s : ℝ} {n l : ι → ℕ} {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, ¬ Allowed (n i) (l i) → p i = 0)
    (hs : HasSum p s)
    (he : second f g c = (∑' i, (∫ x, radialMode (n i) (l i) (3/5*x)^2 ∂gammaLaw) * p i)
      * constant) :
    second f g c ≤ 4656/10000*s*constant := by
  simp_rw [scaled_integral] at he
  rw [he]
  apply mul_le_mul_of_nonneg_right _ constant_pos.le
  have hle (i : ι) : coeff (n i) (l i) * p i ≤ 4656/10000 * p i := by
    by_cases h : Allowed (n i) (l i)
    · exact mul_le_mul_of_nonneg_right (coeff_bound h) (hp i)
    · simp [ha i h]
  have ht := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (coeff_nonneg (n i) (l i)) (hp i)) hle (hs.mul_left _).summable
  exact hasSum_le hle ht.hasSum (hs.mul_left _)

end Strichartz.Free.Gauss
