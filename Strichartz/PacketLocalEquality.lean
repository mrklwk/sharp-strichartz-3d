module

public import Strichartz.PacketLocal
import all Strichartz.PacketLocal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Rigidity at high overlap without a normalization assumption -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology InnerProductSpace ENNReal
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

variable (h : ∀ {g v : H}, Gaussian g → TangentZero g v →
  quad g v ≤ 4656/10000*‖v‖^2*Lens.constant)
include h

/-- A single optimizer with sufficiently large normalized overlap both fixes the
sharp constant and has the full exponential Gaussian form. -/
theorem sharp_of_high_optimizer {f : H} (hf : f ≠ 0)
    (he : J f = value J * ‖f‖^(10/3:ℝ))
    (hl : ∃ g : H, Gaussian g ∧ 5/8*‖f‖^2 ≤ ‖⟪f,g⟫_ℂ‖^2) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) ∧
      ExponentialGaussian f := by
  have hn := norm_pos_iff.mpr hf
  have hc : (↑‖f‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  let u := (↑‖f‖:ℂ)⁻¹ • f
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hn.le,inv_mul_cancel₀ hn.ne']
  have hs : (↑‖f‖:ℂ) • u = f := smul_inv_smul₀ hc f
  have hj : J u = value J := by
    have he' := Variational.scale ‖f‖ hn.le u
    rw [hs, he, mul_comm (value J)] at he'
    exact (mul_left_cancel₀ (by positivity : ‖f‖^(10/3:ℝ) ≠ 0) he').symm
  have ho : HighOverlap u := by
    obtain ⟨g,hg,hi⟩ := hl
    refine ⟨g,hg,?_⟩
    have hnorm : ‖⟪f,g⟫_ℂ‖ = ‖f‖*‖⟪u,g⟫_ℂ‖ := by
      calc
        ‖⟪f,g⟫_ℂ‖ = ‖⟪(↑‖f‖:ℂ) • u,g⟫_ℂ‖ := by rw [hs]
        _ = _ := by rw [inner_smul_left, norm_mul, RCLike.norm_conj,
          Complex.norm_real, Real.norm_of_nonneg hn.le]
    rw [hnorm, mul_pow, mul_comm (5/8:ℝ)] at hi
    exact le_of_mul_le_mul_left hi (by positivity)
  refine ⟨best_of_high_optimizer h hu hj ho,?_⟩
  exact hs ▸ (optimizer_of_high_overlap h hu hj ho).exponential.smul hc

/-- If one maximizing sequence enters the high-overlap region infinitely often,
then the sharp inequality holds for all data. Its equality case is determined
for every nonzero datum in that region. -/
theorem high_overlap_equality {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1)
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J)))
    (hl : ∃ᶠ n in atTop, HighOverlap (u n))
    {f : H} (hf : f ≠ 0)
    (ho : ∃ g : H, Gaussian g ∧ 5/8*‖f‖^2 ≤ ‖⟪f,g⟫_ℂ‖^2) :
    J f = constant * ‖f‖^(10/3:ℝ) ↔ ExponentialGaussian f := by
  refine ⟨?_,fun hg => hg.sharp_mass hf⟩
  intro he
  rw [← exact_of_high_overlap h hu ht hl] at he
  exact (sharp_of_high_optimizer h hf he ho).2

end Strichartz.Free.Gauss
