module

public import Strichartz.FourBlockLowEnds
import all Strichartz.FourBlockLowEnds

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Restriction of the endpoint compression to Cartesian pure powers.
In degree four the two parity sectors have different eigenvalues. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset Real

theorem amp_analysis {n : ℕ} (H : ℕ → ℂ) (x y : ℂ)
    (h : ∀ b ∈ range (n+1), H b = amp n b x y) (j : ℕ) (hj : j ≤ n) :
    ∑ b ∈ range (n+1), (R n b j:ℂ)*H b =
      (if 0=j then x else 0) + (if n=j then y else 0) := by
  calc
    _ = ((∑ b ∈ range (n+1), R n b j*R n b 0 : ℝ):ℂ)*x
       + ((∑ b ∈ range (n+1), R n b j*R n b n : ℝ):ℂ)*y := by
      rw [Complex.ofReal_sum,Complex.ofReal_sum,sum_mul,sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun b hb => ?_
      rw [h b hb,amp_eq n b (mem_range_succ_iff.mp hb),Complex.ofReal_mul,Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [R_orth _ _ _ hj,R_orth _ _ _ hj]
      split_ifs <;> simp

theorem pureRot_amp {n : ℕ} (hn : 0 < n) (H : ℕ → ℂ) (x y : ℂ)
    (h : ∀ b ∈ range (n+1), H b = amp n b x y) :
    pureRot n H = ‖x‖^2 + ‖y‖^2 := by
  rw [pureRot,amp_analysis H x y h 0 (Nat.zero_le _),amp_analysis H x y h n (le_refl _)]
  simp [hn.ne,hn.ne']

theorem amp_norm (n b : ℕ) (x y : ℂ) :
    ‖amp n b x y‖^2 = p n b/2 * ‖x+(-1:ℂ)^b*y‖^2 := by
  rw [amp,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (by positivity),p]
  push_cast
  ring

def charged (n : ℕ) (H : ℕ → ℂ) :=
  ∑ b ∈ range (n+1), (1-p n b)*‖H b‖^2

theorem charged_three (x y : ℂ) :
    charged 3 (fun b => amp 3 b x y) = 3/8*(‖x‖^2 + ‖y‖^2) := by
  norm_num [charged,sum_range_succ,amp_norm,p,Nat.choose,← sub_eq_add_neg]
  linarith only [parallelogram x y]

theorem charged_four (x y : ℂ) :
    charged 4 (fun b => amp 4 b x y) = 13/32*(‖x‖^2 + ‖y‖^2) + 3/64*‖x-y‖^2 := by
  norm_num [charged,sum_range_succ,amp_norm,p,Nat.choose,← sub_eq_add_neg]
  linarith only [parallelogram x y]

end Strichartz.Free.Stability.Hermite.Four
