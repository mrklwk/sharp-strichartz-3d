module

public import Strichartz.OuterEnergy
import all Strichartz.OuterEnergy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A binomial bound which also controls the distance to the center. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Outer

theorem adjacent (n b : ℕ) (hb : b < n/2) :
    p n b*(2*(n+1:ℝ)+D n b) ≤ p n (b+1)*(2*(n+1:ℝ)+D n (b+1)) := by
  have hb' : 2*(b:ℝ)+2 ≤ n := by exact_mod_cast (show 2*b+2 ≤ n by omega)
  have h := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq n b)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at h
  have hs : (b+1:ℝ)*(2*(n+1:ℝ)+D n b) ≤
      (n-b:ℝ)*(2*(n+1:ℝ)+D n (b+1)) := by
    unfold D
    push_cast
    linarith only [mul_nonneg (show (0:ℝ) ≤ n-2*b-1 by linarith only [hb'])
      (show (0:ℝ) ≤ (n-2*(b:ℝ)-1)^2+1 by positivity)]
  unfold p
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (b+1:ℝ) by positivity)
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (n.choose b)),
    congrArg (· * (2*(n+1:ℝ)+D n (b+1))) h]

theorem to_center (n b : ℕ) (hb : b ≤ n) :
    p n b*(2*(n+1:ℝ)+D n b) ≤ p n (n/2)*(2*(n+1:ℝ)+1) := by
  have h (i : ℕ) (hi : i ≤ n/2) :
      p n i*(2*(n+1:ℝ)+D n i) ≤ p n (n/2)*(2*(n+1:ℝ)+1) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      apply mul_le_mul_of_nonneg_left _ (p_nn _ _)
      have e : ((n:ℝ)=2*((n/2:ℕ):ℝ) ∨ (n:ℝ)=2*((n/2:ℕ):ℝ)+1) := by
        exact_mod_cast (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega)
      unfold D
      rcases e with h|h <;> nlinarith only [h]
    | of_succ i hi ih => exact (adjacent _ _ hi).trans ih
  rcases le_or_gt b (n/2) with hi|hi
  · exact h b hi
  have hs := h (n-b) (by omega)
  rw [D,Nat.cast_sub hb,show ((n:ℝ)-2*(n-b:ℝ))^2=D n b by unfold D;ring,p,
    Nat.choose_symm hb] at hs
  exact hs

theorem center_le {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hm : 4.05 ≤ C^2*(3*((n/2:ℕ):ℝ)+1)) :
    1.006*p n (n/2) ≤ C := by
  let m := n/2
  have hc : p n (n/2) ≤ 2*(m.centralBinom:ℝ)/4^m := by
    change p n m ≤ _
    have he : n=2*m ∨ n=2*m+1 := by dsimp [m];omega
    rcases he with h|h
    · rw [h,p,pow_mul,show (2:ℝ)^2=4 by norm_num]
      exact le_rfl
    rw [h,p,pow_succ,pow_mul,show (2:ℝ)^2=4 by norm_num]
    have hi : ((2*m+1).choose m:ℝ) ≤ 2*(m.centralBinom:ℝ) := by
      cases m with
      | zero => norm_num
      | succ m =>
        rw [Nat.choose_succ_succ',Nat.cast_add,two_mul ((m+1).centralBinom:ℝ)]
        exact add_le_add (by exact_mod_cast Nat.choose_le_centralBinom m (m+1)) le_rfl
    field_simp
    linarith only [hi]
  refine (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 1.006)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<3*m+1 by positivity)
  change 4.05 ≤ C^2*(3*(m:ℝ)+1) at hm
  linarith only [central m,mul_le_mul_of_nonneg_right hm (sq_nonneg ((4:ℝ)^m)),
    sq_nonneg ((4:ℝ)^m)]

theorem peak_bound {n b : ℕ} {C : ℝ} (hn : 96 ≤ n) (hb : b ≤ n)
    (hc : 0 ≤ C) (hm : 4.05 ≤ C^2*(3*((n/2:ℕ):ℝ)+1)) :
    p n b*(2.1*n+D n b) ≤ C*(2.1*n) := by
  have hh := to_center n b hb
  have he : (96:ℝ) ≤ n := by exact_mod_cast hn
  have hp : p n b ≤ p n (n/2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.choose_le_middle b n) (by norm_num)) (by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_right hp (show (0:ℝ) ≤ 0.1*n-2 by linarith only [he]),
    mul_le_mul_of_nonneg_right (center_le hc hm) (Nat.cast_nonneg (α:=ℝ) n),
    mul_nonneg (p_nn n (n/2)) (show (0:ℝ) ≤ 0.0126*n-1 by linarith only [he])]

end Strichartz.Free.Stability.Hermite.Outer
