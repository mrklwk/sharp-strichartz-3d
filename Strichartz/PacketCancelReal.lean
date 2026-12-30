module

public import Strichartz.PacketCancel
import all Strichartz.PacketCancel
public import Strichartz.PacketEnergy
import all Strichartz.PacketEnergy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Real and imaginary coefficient arrays for the tensor estimates -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss

theorem packet_cancel_real {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)
    (S : Finset R3) (d : R3 → ℂ)
    (h : TangentZero (wave ha b p q γ) (packetSum ha b p q γ S d)) :
    Tensor.Cancel S (fun x => (d x).re * Real.exp (-‖x‖^2/4)) ∧
    Tensor.Cancel S (fun x => (d x).im * Real.exp (-‖x‖^2/4)) := by
  obtain ⟨hz,hl,ht⟩ := packet_cancel ha b p q hγ S d h
  simp_rw [← Complex.ofReal_pow] at ht
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · simpa only [Complex.re_sum,Complex.zero_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using congrArg Complex.re hz
  · intro x
    simpa only [Complex.re_sum,Complex.zero_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using congrArg Complex.re (hl x)
  · simpa only [Complex.re_sum,Complex.zero_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using congrArg Complex.re ht
  · simpa only [Complex.im_sum,Complex.zero_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add] using congrArg Complex.im hz
  · intro x
    simpa only [Complex.im_sum,Complex.zero_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add] using congrArg Complex.im (hl x)
  · simpa only [Complex.im_sum,Complex.zero_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add] using congrArg Complex.im ht

end Strichartz.Free.Gauss
