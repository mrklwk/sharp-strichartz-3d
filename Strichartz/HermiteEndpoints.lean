module

public import Strichartz.HermiteFinite
import all Strichartz.HermiteFinite

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The complementary energy of the symmetric edge vector. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset

theorem Z_edges (a b r : ℕ) : Z a b (a,b) r = Z a b (0,0) r := by
  simp only [Z,R,K_first,K_last,Nat.choose_self,Nat.choose_zero_right]
  have h : ((-1:ℝ)^r)^2=1 := by rw [← pow_mul,Nat.mul_comm r 2,pow_mul]; norm_num
  calc
    _ = ((-1:ℝ)^r)^2 * ((a.choose r:ℝ) * Real.sqrt (1:ℝ) /
        Real.sqrt (2^a * (a.choose r:ℝ)) * ((b.choose r:ℝ) * Real.sqrt (1:ℝ) /
        Real.sqrt (2^b * (b.choose r:ℝ)))) := by push_cast; ring
    _ = _ := by rw [h,one_mul]; push_cast; rfl

def ends (a b : ℕ) (c : ℂ) (i : Index) :=
  (if i=(0,0) then c else 0) + (if i=(a,b) then c else 0)

theorem proj_ends (a b : ℕ) (c : ℂ) :
    projected a b (ends a b c) = 2*p (a+b) b * ‖c‖^2 := by
  have h0 : (0,0) ∈ box a b := by simp [box]
  have h1 : (a,b) ∈ box a b := by simp [box]
  have h : ∀ r, ‖((Z a b (0,0) r:ℂ)*c + (Z a b (0,0) r:ℂ)*c)‖^2 =
      (Z a b (0,0) r)^2 * (4*‖c‖^2) := by
    intro r
    rw [← two_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_pow,
      sq_abs]
    norm_num
    ring
  simp only [projected,ends,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
    if_pos h0,if_pos h1,Z_edges,h,← sum_mul,edges a b _ (.inl rfl)]
  ring

theorem comp_ends (a b : ℕ) (c : ℂ) (h : (a,b) ≠ (0,0)) :
    (∑ i ∈ box a b, ‖ends a b c i‖^2) - projected a b (ends a b c) =
      2*(1-p (a+b) b)*‖c‖^2 := by
  have h0 : (0,0) ∈ box a b := by simp [box]
  have h1 : (a,b) ∈ box a b := by simp [box]
  have hs (i : Index) : ‖ends a b c i‖^2 =
      (if i=(0,0) then ‖c‖^2 else 0) + (if i=(a,b) then ‖c‖^2 else 0) := by
    unfold ends
    split_ifs with h₁ h₂
    · exact (h (h₂.symm.trans h₁)).elim
    all_goals simp
  simp only [hs,sum_add_distrib,sum_ite_eq',if_pos h0,if_pos h1,proj_ends]
  ring

end Strichartz.Free.Stability.Hermite
