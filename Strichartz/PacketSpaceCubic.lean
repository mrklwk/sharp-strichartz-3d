module

public import Strichartz.PacketSpaceTriple
import all Strichartz.PacketSpaceTriple
public import Strichartz.PacketCircle
import all Strichartz.PacketCircle

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exact cubic Gaussian moment as a triple sum

Each term has a real weight even when its radial argument is negative.
The complex coefficients enter only through the real part of their product. -/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
open Lens Variational

private theorem integrate_triple {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset R3) (f : R3 → R3 → R3 → X → ℂ)
    (hi : ∀ r t u, Integrable (f r t u) μ) :
    (∫ x, (∑ r ∈ s, ∑ t ∈ s, ∑ u ∈ s, f r t u x).re ∂μ) =
      (∑ r ∈ s, ∑ t ∈ s, ∑ u ∈ s, ∫ x, f r t u x ∂μ).re := by
  have h₂ (r t) := integrable_finsetSum s (fun u _ => hi r t u)
  have h₁ (r) := integrable_finsetSum s (fun t _ => h₂ r t)
  have h₀ := integrable_finsetSum s (fun r _ => h₁ r)
  erw [integral_re h₀, integral_finsetSum s (fun r _ => h₁ r)]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro r _
  erw [integral_finsetSum s (fun t _ => h₂ r t)]
  apply Finset.sum_congr rfl
  intro t _
  exact integral_finsetSum s (fun u _ => hi r t u)

private theorem kernelSum_cube (s : Finset R3) (c : R3 → ℂ) (x : Lens.Space) (z : ℂ) :
    kernelDensity x * (‖kernelSum s c x z‖^2 * (kernelSum s c x z).re) =
      (∑ r ∈ s, ∑ t ∈ s, ∑ u ∈ s, (conj (c r)*c t*c u) *
        ((↑(kernelDensity x):ℂ) * conj (packetRatio r x z) *
          (packetRatio t x z * packetRatio u x z))).re := by
  have he (w : ℂ) : kernelDensity x * (‖w‖^2 * w.re) =
      ((↑(kernelDensity x):ℂ) * (conj w * (w*w))).re := by
    rw [← mul_assoc (conj w), Complex.conj_mul', ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [he, kernelSum, map_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  apply congrArg Complex.re
  simp only [map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem kernelSum_spatial_cube (s : Finset R3) (c : R3 → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (∫ x, kernelDensity x * (‖kernelSum s c x z‖^2 * (kernelSum s c x z).re)) =
      (∑ r ∈ s, ∑ t ∈ s, ∑ u ∈ s, (conj (c r)*c t*c u) *
        (↑(2/π*Lens.constant) * ↑(tripleWeight r t u)) * triplePhase r t u z).re := by
  let f := fun r t u x => (conj (c r)*c t*c u) *
    ((↑(kernelDensity x):ℂ) * conj (packetRatio r x z) *
      (packetRatio t x z * packetRatio u x z))
  have hi (r t u) : Integrable (f r t u) := (packetTriple_spatial r t u hz).1.const_mul _
  simp only [kernelSum_cube]
  erw [integrate_triple s f hi]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  unfold f
  erw [integral_const_mul, (packetTriple_spatial r t u hz).2]
  ring

theorem kernelThird_by_phase (s : Finset R3) (c : R3 → ℂ) :
    kernelThird s c =
      1/2 * (∑ r ∈ s, ∑ t ∈ s, ∑ u ∈ s, (conj (c r)*c t*c u) *
        (↑(2/π*Lens.constant) * ↑(tripleWeight r t u)) *
          ∫ θ in window, triplePhase r t u (diskPoint θ)).re := by
  let f := fun r t u θ => (conj (c r)*c t*c u) *
    ((↑(2/π*Lens.constant):ℂ) * ↑(tripleWeight r t u)) * triplePhase r t u (diskPoint θ)
  have hf (r t u) : Integrable (f r t u) (volume.restrict window) :=
    (triplePhase_integrable r t u).const_mul _
  have hd (θ : ℝ) : ‖diskPoint θ‖ = 1 := by simp [diskPoint, circleMap_zero, Complex.norm_exp]
  have hi := (packetSum_integral one_pos 0 0 0 (γ := 1) norm_one s c
    (φ := fun z => ‖z‖^2 * z.re) (by fun_prop) (cubic _ _ _)).1
  rw [kernelThird, kernelMean, integral_prod _ hi]
  simp only [kernelField, kernelSum_spatial_cube s c (hd _)]
  erw [integrate_triple s f hf]
  congr 1
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  unfold f
  erw [integral_const_mul]

private theorem triple_coeff (r t u : R3) (c : ℂ) :
    1/2 * (c * (↑(2/π*Lens.constant) * ↑(tripleWeight r t u)) *
          ∫ θ in window, triplePhase r t u (diskPoint θ)).re =
      Lens.constant * (c.re * tripleWeight r t u *
        (∑' j : ℕ, ((‖r‖^2/10)*tripleRadial t u)^j / (j.factorial:ℝ)^2)) := by
  unfold triplePhase
  rw [quadratic_circle_integral, mul_comm (tripleRadial t u) (‖r‖^2/10)]
  generalize (∑' j : ℕ, ((‖r‖^2/10)*tripleRadial t u)^j / (j.factorial:ℝ)^2) = w
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

theorem kernelThird_series (s : Finset R3) (c : R3 → ℂ) :
    kernelThird s c = Lens.constant *
      ∑ r ∈ s, ∑ t ∈ s, ∑ u ∈ s, (conj (c r)*c t*c u).re *
        exp (-(‖r‖^2 + ‖t‖^2 + ‖u‖^2)/4 + 3/10*⟪r,t+u⟫_ℝ) *
        (∑' j : ℕ, ((‖r‖^2/10)*((‖t‖^2 + ‖u‖^2 - 3*⟪t,u⟫_ℝ)/10))^j /
          (j.factorial:ℝ)^2) := by
  rw [kernelThird_by_phase]
  simp only [Complex.re_sum, Finset.mul_sum, triple_coeff]
  rfl

end Strichartz.Free.Gauss
