module

public import Strichartz.PacketSpacePair
import all Strichartz.PacketSpacePair
public import Strichartz.SharpGaussKernel
import all Strichartz.SharpGaussKernel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Spatial quadratic moment of two translates -/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
open Lens

private theorem integral_coord (f : R3 → ℂ) (hf : Continuous f) :
    (∫ x, f (coord x)) = ∫ y, f y := by
  rw [← integral_map coord_volume.measurable.aemeasurable hf.aestronglyMeasurable,
    coord_volume.map_eq]

private theorem kernelDensity_complex (x : Lens.Space) :
    (↑(kernelDensity x):ℂ) =
      ↑(π ^ (-5/2:ℝ)) * Complex.exp (-(5/3:ℂ)*(↑‖coord x‖:ℂ)^2) := by
  rw [kernelDensity, Complex.ofReal_mul, Complex.ofReal_exp, ← coord_sq]
  push_cast
  ring_nf

private theorem spatial_mass :
    (↑(π ^ (-5/2:ℝ)):ℂ) * (∫ y : R3, Complex.exp (-(5/3:ℂ)*(↑‖y‖:ℂ)^2)) =
      (↑(2/π*Lens.constant):ℂ) := by
  rw [← integral_coord (fun y => Complex.exp (-(5/3:ℂ)*(↑‖y‖:ℂ)^2)) (by fun_prop)]
  erw [← integral_const_mul]
  simp only [← kernelDensity_complex, ← kernel_density]
  erw [integral_complex_ofReal, ground_density, Strichartz.Space.gaussDen, Lens.constant]
  congr 1
  ring

def packetPairWeight (r t : R3) :=
  exp (-(‖r‖^2 + ‖t‖^2)/4 + 3/10*⟪r,t⟫_ℝ)

def packetPairPhase (r t : R3) (z : ℂ) :=
  Complex.exp (-(↑(‖t‖^2/10:ℝ)*z^2 + ↑(‖r‖^2/10:ℝ)*(conj z)^2))

private theorem phase_simplify (r t : R3) {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (-(↑‖r‖:ℂ)^2/4 * (1+(conj z)^2) - (↑‖t‖:ℂ)^2/4 * (1+z^2)) *
    Complex.exp (((conj z)^2 * (↑‖r‖:ℂ)^2 + z^2 * (↑‖t‖:ℂ)^2 +
      2*conj z*z*(↑⟪r,t⟫_ℝ:ℂ)) / (4*(5/3:ℂ))) =
      (↑(packetPairWeight r t):ℂ) * packetPairPhase r t z := by
  rw [mul_assoc 2 (conj z) z, Complex.conj_mul', hz, packetPairWeight, packetPairPhase,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem packetPair_spatial (r t : R3) {z : ℂ} (hz : ‖z‖ = 1) :
    Integrable (fun x => (↑(kernelDensity x):ℂ) * conj (packetRatio r x z) *
      packetRatio t x z) ∧
    (∫ x, (↑(kernelDensity x):ℂ) * conj (packetRatio r x z) * packetRatio t x z) =
      (↑(2/π*Lens.constant):ℂ) * ↑(packetPairWeight r t) * packetPairPhase r t z := by
  let f := fun y : R3 => Complex.exp (-(5/3:ℂ) * (↑‖y‖:ℂ)^2 -
    (↑⟪y,r⟫_ℝ:ℂ)*conj z - (↑⟪y,t⟫_ℝ:ℂ)*z)
  let k := Complex.exp (-(↑‖r‖:ℂ)^2/4 * (1+(conj z)^2) - (↑‖t‖:ℂ)^2/4 * (1+z^2))
  have h (x : Lens.Space) : (↑(kernelDensity x):ℂ) * conj (packetRatio r x z) *
      packetRatio t x z = (↑(π ^ (-5/2:ℝ)):ℂ) * k * f (coord x) := by
    simp only [kernelDensity_complex, packetRatio, ← Complex.exp_conj, map_sub, map_add, map_mul,
      map_neg, map_div₀, map_pow, map_ofNat, map_one, Complex.conj_ofReal, k, f,
      mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp only [h]
  have hp := cexp_pair r t (b := 5/3) (by norm_num) (conj z) z
  refine ⟨(coord_volume.integrable_comp_of_integrable hp.1).const_mul _, ?_⟩
  erw [integral_const_mul]
  erw [integral_coord f (by unfold f; fun_prop)]
  unfold f k
  rw [hp.2]
  rw [← spatial_mass]
  rw [mul_assoc _ (↑(packetPairWeight r t):ℂ), ← phase_simplify r t hz]
  ring

end Strichartz.Free.Gauss
