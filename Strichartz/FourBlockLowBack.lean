module

public import Strichartz.FourBlockLowSum
import all Strichartz.FourBlockLowSum
public import Strichartz.FourRotate
import all Strichartz.FourRotate

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Retrieving the two Cartesian pure coefficients in the polar basis. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset

theorem turn_inverse (n i : ℕ) (hi : i ≤ n) (u : ℕ → ℂ) :
    ∑ b ∈ range (n+1), (R n i b:ℂ)*(∑ j ∈ range (n+1), (R n j b:ℂ)*u j) = u i := by
  have hr (j : ℕ) (hj : j ∈ range (n+1)) :
      ∑ b ∈ range (n+1), R n i b * R n j b = if i=j then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [Fin.ext_iff] using
      Gauss.Signed.Angular.rows n ⟨i,by omega⟩ ⟨j,mem_range.mp hj⟩
  simp only [mul_sum,← mul_assoc,← Complex.ofReal_mul]
  rw [sum_comm]
  simp only [← sum_mul,← Complex.ofReal_sum]
  rw [sum_eq_single_of_mem i (mem_range_succ_iff.mpr hi)]
  · rw [hr i (mem_range_succ_iff.mpr hi),if_pos rfl,Complex.ofReal_one,one_mul]
  · intro j hj hne
    rw [hr j hj,if_neg hne.symm,Complex.ofReal_zero,zero_mul]

theorem turn_extract (g : Index → ℂ) (n : ℕ) (c : ℂ) (i : ℕ) (hi : i ≤ n)
    (he : ∀ b : ℕ, b ≤ n → R n b i = R n i b) :
    ∑ b ∈ range (n+1), (R n b i:ℂ)*(c * turn g (n-b,b)) =
      c * ((-Complex.I)^i * g (n-i,i)) := by
  refine Eq.trans ?_ (congrArg (c * ·)
    (turn_inverse n i hi (fun j => (-Complex.I)^j * g (n-j,j))))
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have h := mem_range_succ_iff.mp hb
  simp only [turn,Nat.sub_add_cancel h,he b h]
  rw [mul_left_comm]

theorem pure_turn (g : Index → ℂ) (n : ℕ) (c : ℂ) :
    pureRot n (fun b => c * turn g (n-b,b)) =
      ‖c‖^2 * (‖g (n,0)‖^2 + ‖g (0,n)‖^2) := by
  rw [pureRot,turn_extract g n c 0 (Nat.zero_le _) (fun b h => (ends_symm n b h).1),
    turn_extract g n c n le_rfl (fun b h => (ends_symm n b h).2)]
  simp only [Nat.sub_zero,Nat.sub_self,norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,
    one_mul,mul_pow,mul_add]

end Strichartz.Free.Stability.Hermite.Four
