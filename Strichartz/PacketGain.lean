module

public import Strichartz.PacketGainDegree
import all Strichartz.PacketGainDegree
public import Strichartz.PacketColumnSum
import all Strichartz.PacketColumnSum
public import Strichartz.PacketNormalCoords
import all Strichartz.PacketNormalCoords
public import Strichartz.PacketQuadratic
import all Strichartz.PacketQuadratic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Refined quadratic bound using the curvature column

The coefficient 0.394304 bounds the entire spectrum from degree six on.
The two exceptional traces in degrees three and four are measured by
exactly the column occurring in the Gaussian second variation. -/
noncomputable section
open Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
open Tensor Frame PacketCancel

variable (S : Finset R3) (d : R3 → ℂ)

private theorem moment_coordinate (a : R3 → ℝ) :
    M S a 1 1 = ∑ i, (∑ x ∈ S, a x * ⟪e i,x⟫_ℝ * ‖x‖^2)^2 := by
  have hd (x y) : ∑ i, ⟪e i,x⟫_ℝ * ⟪e i,y⟫_ℝ = ⟪x,y⟫_ℝ := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
    exact sum_X_mul x y
  simp only [M, pow_one, pow_two (∑ x ∈ S, _), sum_mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← hd, mul_sum]
  exact sum_congr rfl fun i _ => by ring

private theorem vec_arrays (u : R3) :
    ‖vec S d u‖^2 = (∑ x ∈ S, realArray d x * ⟪u,x⟫_ℝ * ‖x‖^2)^2 +
      (∑ x ∈ S, imagArray d x * ⟪u,x⟫_ℝ * ‖x‖^2)^2 := by
  have hv : vec S d u =
      ↑(∑ x ∈ S, realArray d x * ⟪u,x⟫_ℝ * ‖x‖^2 : ℝ) -
      ↑(∑ x ∈ S, imagArray d x * ⟪u,x⟫_ℝ * ‖x‖^2 : ℝ) * Complex.I := by
    rw [vec, Complex.ofReal_sum, Complex.ofReal_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    apply Complex.ext <;> simp only [weight, X, Frame.sq, ← Complex.ofReal_pow, realArray, imagArray,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [hv, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem scalar_arrays :
    ‖scalar S d‖^2 = M S (realArray d) 0 2 + M S (imagArray d) 0 2 := by
  rw [M_zero, M_zero]
  have hv : scalar S d =
      ↑(∑ x ∈ S, realArray d x * (‖x‖^2)^2 : ℝ) -
      ↑(∑ x ∈ S, imagArray d x * (‖x‖^2)^2 : ℝ) * Complex.I := by
    rw [scalar, Complex.ofReal_sum, Complex.ofReal_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    apply Complex.ext <;> simp only [weight, Frame.sq, ← Complex.ofReal_pow, realArray, imagArray,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [hv, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem column_arrays :
    columnMass S d = (M S (realArray d) 1 1/80 + M S (realArray d) 0 2/960) +
      (M S (imagArray d) 1 1/80 + M S (imagArray d) 0 2/960) := by
  simp only [columnMass, vec_arrays, sum_add_distrib, scalar_arrays, moment_coordinate]
  ring

theorem kernel_gain_arrays (hr : Cancel S (realArray d)) (hi : Cancel S (imagArray d)) :
    kernelSecond S d ≤ (394304/1000000 * kernelGram S d + 61696/1000000 * columnMass S d) *
      Lens.constant := by
  rw [second_arrays, gram_arrays, column_arrays, mul_comm Lens.constant]
  apply mul_le_mul_of_nonneg_right _ Lens.constant_pos.le
  linarith only [gain_sum S _ hr, gain_sum S _ hi]

theorem kernel_gain {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)
    (S : Finset R3) (d : R3 → ℂ)
    (ht : TangentZero (wave ha b p q γ) (packetSum ha b p q γ S d)) :
    kernelSecond S d ≤ (394304/1000000 * kernelGram S d + 61696/1000000 * columnMass S d) *
      Lens.constant := by
  obtain ⟨hr,hi⟩ := packet_cancel_real ha b p q hγ S d ht
  exact kernel_gain_arrays S d hr hi

end Strichartz.Free.Gauss
