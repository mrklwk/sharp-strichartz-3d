module

public import Strichartz.FourBlockDefect
import all Strichartz.FourBlockDefect
public import Strichartz.BasisCollisionNorm
import all Strichartz.BasisCollisionNorm

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The high-degree comparison in the existing rotation and Gram notation. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset Real

theorem amp_eq (n b : ℕ) (hb : b ≤ n) (x y : ℂ) :
    amp n b x y = (R n b 0:ℂ)*x + (R n b n:ℂ)*y := by
  have he : K n b n = (-1:ℝ)^b := by
    simpa [K0] using K_flip n b 0 hb (Nat.zero_le _)
  rw [amp,R,R,K0,he,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,mul_one,
    one_mul,sqrt_div (Nat.cast_nonneg _)]
  push_cast
  ring

def pureRot (n : ℕ) (H : ℕ → ℂ) :=
  ‖∑ b ∈ range (n+1), (R n b 0:ℂ)*H b‖^2 + ‖∑ b ∈ range (n+1), (R n b n:ℂ)*H b‖^2

theorem pureRot_eq (n : ℕ) (H : ℕ → ℂ) : pureRot n H = pureMass n H := by
  have h₁ : first n H = ∑ b ∈ range (n+1), (R n b 0:ℂ)*H b := by
    refine sum_congr rfl fun b hb => ?_
    rw [amp_eq n b (mem_range_succ_iff.mp hb),mul_one,mul_zero,add_zero]
  have h₂ : second n H = ∑ b ∈ range (n+1), (R n b n:ℂ)*H b := by
    refine sum_congr rfl fun b hb => ?_
    rw [amp_eq n b (mem_range_succ_iff.mp hb),mul_zero,mul_one,zero_add]
  rw [pureMass,pureRot,h₁,h₂]

theorem gram_defect (n : ℕ) (hn : 5 ≤ n) (F : ℕ → Index → ℂ)
    (hz : ∀ b ∈ range (n+1),∀ i ∈ forbidden (n-b) b, F b i = 0) :
    2/5*(pureRot n (fun b => F b (0,0)) + pureRot n (fun b => F b (n-b,b))) ≤
      ∑ b ∈ range (n+1), ((∑ i ∈ box (n-b) b, ‖F b i‖^2) - projected (n-b) b (F b)) := by
  rw [pureRot_eq,pureRot_eq]
  exact (projection_defect n hn F hz).trans_eq
    (sum_congr rfl fun b _ => residual_norm (n-b,b) (F b))

end Strichartz.Free.Stability.Hermite.Four
