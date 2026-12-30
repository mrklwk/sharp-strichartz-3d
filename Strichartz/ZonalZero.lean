module

public import Strichartz.PacketPolynomial
import all Strichartz.PacketPolynomial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The degree-zero mass is precisely the squared overlap with the reference Gaussian. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss

theorem packet_zero {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ}
    (hγ : ‖γ‖ = 1) (S : Finset R3) (d : R3 → ℂ) :
    PolynomialTest.mass S (PacketCancel.weight d) 0 =
      ‖⟪wave ha b p q γ, packetSum ha b p q γ S d⟫_ℂ‖^2 := by
  have he : ⟪wave ha b p q γ, packetSum ha b p q γ S d⟫_ℂ =
      ∑ r ∈ S, PacketCancel.weight d r := by
    rw [packetSum,inner_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_smul_right,wave_inner ha b p _ _ hγ,add_sub_cancel_left]
    simp [PacketCancel.weight,Complex.ofReal_exp]
  rw [he,Complex.sq_norm,Complex.normSq_apply]
  simp [PolynomialTest.mass,Tensor.G,Tensor.g,Tensor.M_zero,Complex.re_sum,Complex.im_sum,sq]

end Strichartz.Free.Gauss
