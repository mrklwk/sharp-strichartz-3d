module

public import Strichartz.PacketSpaceIntegral
import all Strichartz.PacketSpaceIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The spatial cubic moment

The two unconjugated packets combine into the packet for the sum of
their offsets, with a scalar factor independent of the spatial variable. -/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
open Lens Variational

theorem packetRatio_mul (t u : R3) (x : Lens.Space) (z : ℂ) :
    packetRatio t x z * packetRatio u x z =
      Complex.exp ((↑⟪t,u⟫_ℝ:ℂ)/2 * (1+z^2)) * packetRatio (t+u) x z := by
  simp only [packetRatio, ← Complex.exp_add, ← Complex.ofReal_pow, norm_add_sq_real, inner_add_right]
  push_cast
  congr 1
  ring

def tripleWeight (r t u : R3) :=
  exp (-(‖r‖^2 + ‖t‖^2 + ‖u‖^2)/4 + 3/10*⟪r,t+u⟫_ℝ)

def tripleRadial (t u : R3) := (‖t‖^2 + ‖u‖^2 - 3*⟪t,u⟫_ℝ)/10

def triplePhase (r t u : R3) (z : ℂ) :=
  Complex.exp (-(↑(tripleRadial t u)*z^2 + ↑(‖r‖^2/10:ℝ)*(conj z)^2))

private theorem triple_combine (r t u : R3) (z : ℂ) :
    Complex.exp ((↑⟪t,u⟫_ℝ:ℂ)/2 * (1+z^2)) * ↑(packetPairWeight r (t+u)) *
      packetPairPhase r (t+u) z = ↑(tripleWeight r t u) * triplePhase r t u z := by
  simp only [packetPairWeight, packetPairPhase, tripleWeight, triplePhase, tripleRadial,
    Complex.ofReal_exp, ← Complex.exp_add, norm_add_sq_real]
  push_cast
  congr 1
  ring

theorem packetTriple_spatial (r t u : R3) {z : ℂ} (hz : ‖z‖ = 1) :
    Integrable (fun x => (↑(kernelDensity x):ℂ) * conj (packetRatio r x z) *
      (packetRatio t x z * packetRatio u x z)) ∧
    (∫ x, (↑(kernelDensity x):ℂ) * conj (packetRatio r x z) *
      (packetRatio t x z * packetRatio u x z)) =
      (↑(2/π*Lens.constant):ℂ) * ↑(tripleWeight r t u) * triplePhase r t u z := by
  let k := Complex.exp ((↑⟪t,u⟫_ℝ:ℂ)/2 * (1+z^2))
  have he (x : Lens.Space) : (↑(kernelDensity x):ℂ) * conj (packetRatio r x z) *
      (packetRatio t x z * packetRatio u x z) =
      k * ((↑(kernelDensity x):ℂ) * conj (packetRatio r x z) * packetRatio (t+u) x z) := by
    rw [packetRatio_mul]
    unfold k
    ring
  simp only [he]
  have hp := packetPair_spatial r (t+u) hz
  refine ⟨hp.1.const_mul _, ?_⟩
  erw [integral_const_mul, hp.2]
  rw [mul_assoc _ (↑(tripleWeight r t u):ℂ), ← triple_combine]
  unfold k
  ring

theorem triplePhase_integrable (r t u : R3) :
    Integrable (fun θ => triplePhase r t u (diskPoint θ)) (volume.restrict window) := by
  have hd : Continuous diskPoint := (continuous_circleMap 0 1).comp continuous_neg
  have h : Continuous (fun θ => triplePhase r t u (diskPoint θ)) := by
    unfold triplePhase
    fun_prop
  exact (h.integrableOn_Icc (μ := volume) (a := -(π/2)) (b := π/2)).mono_set Set.Ioo_subset_Icc_self

end Strichartz.Free.Gauss
