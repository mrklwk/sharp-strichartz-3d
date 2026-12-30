module

public import Strichartz.PacketCircle
import all Strichartz.PacketCircle
public import Strichartz.PacketSpaceIntegral
import all Strichartz.PacketSpaceIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The exact second moment as a double sum of packet kernels -/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
open Lens Variational

private theorem integrate_double {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset R3) (f : R3 → R3 → X → ℂ)
    (hi : ∀ r t, Integrable (f r t) μ) :
    (∫ x, ∑ r ∈ s, ∑ t ∈ s, f r t x ∂μ) = ∑ r ∈ s, ∑ t ∈ s, ∫ x, f r t x ∂μ := by
  erw [integral_finsetSum s (fun r _ => integrable_finsetSum s (fun t _ => hi r t))]
  apply Finset.sum_congr rfl
  intro r _
  exact integral_finsetSum s (fun t _ => hi r t)

private theorem kernelSum_square (s : Finset R3) (c : R3 → ℂ) (x : Lens.Space) (z : ℂ) :
    (↑(kernelDensity x * ‖kernelSum s c x z‖^2):ℂ) =
      ∑ r ∈ s, ∑ t ∈ s, (conj (c r)*c t) *
        ((↑(kernelDensity x):ℂ) * conj (packetRatio r x z) * packetRatio t x z) := by
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', kernelSum, map_sum]
  simp only [map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem kernelSum_spatial (s : Finset R3) (c : R3 → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (↑(∫ x, kernelDensity x * ‖kernelSum s c x z‖^2):ℂ) =
      ∑ r ∈ s, ∑ t ∈ s, (conj (c r)*c t) *
        (↑(2/π*Lens.constant) * ↑(packetPairWeight r t)) * packetPairPhase r t z := by
  let f := fun r t x => (conj (c r)*c t) *
    ((↑(kernelDensity x):ℂ) * conj (packetRatio r x z) * packetRatio t x z)
  have hi (r t) : Integrable (f r t) := (packetPair_spatial r t hz).1.const_mul _
  erw [← integral_complex_ofReal]
  simp only [kernelSum_square]
  erw [integrate_double s f hi]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  unfold f
  erw [integral_const_mul, (packetPair_spatial r t hz).2]
  ring

theorem packetPair_phase_integrable (r t : R3) :
    Integrable (fun θ => packetPairPhase r t (diskPoint θ)) (volume.restrict window) := by
  have hd : Continuous diskPoint := (continuous_circleMap 0 1).comp continuous_neg
  have h : Continuous (fun θ => packetPairPhase r t (diskPoint θ)) := by
    unfold packetPairPhase
    fun_prop
  exact (h.integrableOn_Icc (μ := volume) (a := -(π/2)) (b := π/2)).mono_set Set.Ioo_subset_Icc_self

theorem kernelSecond_by_phase (s : Finset R3) (c : R3 → ℂ) :
    (↑(kernelSecond s c):ℂ) =
      1/2 * ∑ r ∈ s, ∑ t ∈ s, (conj (c r)*c t) *
        (↑(2/π*Lens.constant) * ↑(packetPairWeight r t)) *
          ∫ θ in window, packetPairPhase r t (diskPoint θ) := by
  let f := fun r t θ => (conj (c r)*c t) *
    ((↑(2/π*Lens.constant):ℂ) * ↑(packetPairWeight r t)) * packetPairPhase r t (diskPoint θ)
  have hf (r t) : Integrable (f r t) (volume.restrict window) :=
    (packetPair_phase_integrable r t).const_mul _
  have hd (θ : ℝ) : ‖diskPoint θ‖ = 1 := by simp [diskPoint, circleMap_zero, Complex.norm_exp]
  have hi := (packetSum_integral one_pos 0 0 0 (γ := 1) norm_one s c
    (φ := fun z => ‖z‖^2) (by fun_prop) (abs_square _ _ _)).1
  rw [kernelSecond, kernelMean, integral_prod _ hi, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  erw [← integral_complex_ofReal]
  simp only [kernelField, kernelSum_spatial s c (hd _)]
  erw [integrate_double s f hf]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  unfold f
  erw [integral_const_mul]

theorem packetPair_phase_mean (r t : R3) :
    (∫ θ in window, packetPairPhase r t (diskPoint θ)) =
      (π:ℂ) * ↑((∑' j : ℕ, ((‖r‖^2/10)*(‖t‖^2/10))^j / (j.factorial:ℝ)^2):ℝ) := by
  unfold packetPairPhase
  rw [quadratic_circle_integral, mul_comm (‖t‖^2/10) (‖r‖^2/10)]

private theorem coeff_phase (r t : R3) (c : ℂ) :
    (1/2 * (c * (↑(2/π*Lens.constant) * ↑(packetPairWeight r t)) *
          ∫ θ in window, packetPairPhase r t (diskPoint θ))).re =
      Lens.constant * (c.re * packetPairWeight r t *
        (∑' j : ℕ, ((‖r‖^2/10)*(‖t‖^2/10))^j / (j.factorial:ℝ)^2)) := by
  rw [packetPair_phase_mean]
  generalize (∑' j : ℕ, ((‖r‖^2/10)*(‖t‖^2/10))^j / (j.factorial:ℝ)^2) = w
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  field_simp
  ring

theorem kernelSecond_series (s : Finset R3) (c : R3 → ℂ) :
    kernelSecond s c = Lens.constant *
      ∑ r ∈ s, ∑ t ∈ s, (conj (c r)*c t).re *
        exp (-(‖r‖^2 + ‖t‖^2)/4 + 3/10*⟪r,t⟫_ℝ) *
        (∑' j : ℕ, ((‖r‖^2/10)*(‖t‖^2/10))^j / (j.factorial:ℝ)^2) := by
  rw [← Complex.ofReal_re (kernelSecond s c), kernelSecond_by_phase s c]
  simp only [Finset.mul_sum, Complex.re_sum, coeff_phase]
  rfl
end Strichartz.Free.Gauss
