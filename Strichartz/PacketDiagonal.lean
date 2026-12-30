module

public import Strichartz.PacketEnergy
import all Strichartz.PacketEnergy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Grouping packet energies by total degree -/
noncomputable section
namespace Strichartz.Free.Gauss.Tensor

private def degree (p : ℕ × ℕ) : ℕ := p.1 + 2*p.2

/-- The fiber of degree n consists of the pairs (n − 2j, j) for 0 ≤ j ≤ ⌊n/2⌋. -/
private def degreeEquiv (n : ℕ) : Fin (n/2 + 1) ≃ (degree ⁻¹' {n}) where
  toFun j := ⟨(n - 2*j.val, j.val), by
    change n - 2*j.val + 2*j.val = n
    omega⟩
  invFun p := ⟨p.val.2, by
    have hp : p.val.1 + 2*p.val.2 = n := p.property
    omega⟩
  left_inv _ := rfl
  right_inv p := by
    have hp : p.val.1 + 2*p.val.2 = n := p.property
    apply Subtype.ext
    apply Prod.ext
    · change n - 2*p.val.2 = p.val.1
      omega
    · rfl

theorem diagonal_sum (S : Finset R3) (a : R3 → ℝ) {Q : ℝ}
    (h : HasSum (fun p : ℕ × ℕ => W S a p.1 p.2) Q) :
    HasSum (total S a) Q := by
  have he (n : ℕ) : (∑' p : (degree ⁻¹' {n}), W S a p.val.1 p.val.2) = total S a n := by
    rw [← (degreeEquiv n).tsum_eq, tsum_fintype, total, Finset.sum_range]
    rfl
  have hs := h.tsum_fiberwise degree
  simp_rw [he] at hs
  exact hs

end Strichartz.Free.Gauss.Tensor
