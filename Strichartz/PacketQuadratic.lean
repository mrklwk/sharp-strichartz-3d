module

public import Strichartz.PacketExpand
import all Strichartz.PacketExpand
public import Strichartz.PacketSpaceSum
import all Strichartz.PacketSpaceSum
public import Strichartz.PacketCancelReal
import all Strichartz.PacketCancelReal
public import Strichartz.PacketQuadraticLimit
import all Strichartz.PacketQuadraticLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The quadratic Gaussian estimate for arbitrary orthogonal residuals -/
noncomputable section
open Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
open Tensor

variable (S : Finset R3) (d : R3 → ℂ)

def realArray (x : R3) := (d x).re * exp (-‖x‖^2/4)
def imagArray (x : R3) := (d x).im * exp (-‖x‖^2/4)

theorem gram_arrays :
    kernelGram S d = gramValue S (realArray d) + gramValue S (imagArray d) := by
  simp only [kernelGram, Complex.re_sum, gramValue, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have he : Complex.exp (-(↑‖y-x‖:ℂ)^2/4) =
      ↑(exp (-‖x‖^2/4) * exp (-‖y‖^2/4) * exp (1/2*⟪x,y⟫_ℝ)) := by
    rw [← Real.exp_add,← Real.exp_add,Complex.ofReal_exp]
    congr 1
    rw [← Complex.ofReal_pow,norm_sub_sq_real,real_inner_comm x y]
    push_cast
    ring
  rw [he]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    Complex.conj_im,realArray,imagArray]
  ring

theorem second_arrays :
    kernelSecond S d =
      Lens.constant * (secondValue S (realArray d) + secondValue S (imagArray d)) := by
  rw [kernelSecond_series]
  congr 1
  simp only [secondValue,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show -(‖x‖^2+‖y‖^2)/4 = -‖x‖^2/4 + -‖y‖^2/4 by ring,
    Real.exp_add,Real.exp_add]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,realArray,imagArray,series]
  ring

theorem kernel_quadratic_arrays
    (hr : Cancel S (realArray d)) (hi : Cancel S (imagArray d)) :
    kernelSecond S d ≤ 4656/10000 * kernelGram S d * Lens.constant := by
  rw [gram_arrays,second_arrays,mul_comm Lens.constant,mul_add]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (second_le S _ hr) (second_le S _ hi)) Lens.constant_pos.le

theorem kernel_quadratic {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) (γ : ℂ)
    (hγ : ‖γ‖ = 1) (S : Finset R3) (d : R3 → ℂ)
    (ht : TangentZero (wave ha b p q γ) (packetSum ha b p q γ S d)) :
    kernelSecond S d ≤ 4656/10000 * kernelGram S d * Lens.constant := by
  obtain ⟨hr,hi⟩ := packet_cancel_real ha b p q hγ S d ht
  exact kernel_quadratic_arrays S d hr hi

/-- No finite expansion, curvature assumption or overlap assumption is required. -/
theorem quadratic {g v : H} (hg : Gaussian g) (ht : TangentZero g v) :
    quad g v ≤ 4656/10000 * ‖v‖^2 * Lens.constant :=
  quadratic_limit kernel_quadratic hg ht

end Strichartz.Free.Gauss
