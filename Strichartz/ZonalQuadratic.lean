module

public import Strichartz.ZonalPositive
import all Strichartz.ZonalPositive
public import Strichartz.SharpGaussSpectrumBin
import all Strichartz.SharpGaussSpectrumBin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The same positive summands diagonalize the second moment.
This calculation uses the full generalized binomial coefficients. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Zonal
open Tensor Spectrum

set_option maxHeartbeats 600000 in
theorem beta_fold (n l j : ℕ) (hj : j ≤ n) :
    beta n l * bin n j * bin ((n:ℝ)+l+1/2) j * (j.factorial:ℝ)^2 * 16^j =
    beta (n-j) l := by
  induction j with
  | zero => simp [bin]
  | succ j ih =>
    have hj' : j ≤ n := by omega
    rw [bin,bin,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ (16:ℝ)]
    calc
      _ = (beta n l * bin n j * bin ((n:ℝ)+l+1/2) j * (j.factorial:ℝ)^2 * 16^j) *
        (4 * eig (n-j) l) := by
          rw [eig,Nat.cast_sub hj']
          field_simp
          ring
      _ = _ := by
          rw [ih hj',show n-j=n-(j+1)+1 by omega,beta]
          exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (eig_pos _ _).ne')

theorem scalar (k l j : ℕ) :
    w (2*k+l) j / g (2*k+l) * beta k l =
      coeffTerm (j+k) l j * beta (j+k) l := by
  have h := beta_fold (j+k) l j (by omega)
  rw [Nat.add_sub_cancel_left] at h
  rw [← h,coeffTerm,show 2*(j+k)+l-2*j=2*k+l by omega,w,g,
    pow_mul (1/10:ℝ),pow_mul (2/5:ℝ)]
  rw [show (2/5:ℝ)^2=(1/10:ℝ)^2*16 by norm_num,mul_pow ((1/10:ℝ)^2)]
  rw [show (3/10:ℝ)=3/5*(1/2) by norm_num,mul_pow]
  field_simp

theorem weighted_Z (k l j : ℕ) (x y : R3) :
    (w (2*k+l) j/g (2*k+l) * (R x^j*R y^j)) * Z k l x y =
    coeffTerm (j+k) l j * Z (j+k) l x y := by
  rw [Z_apply,Z_apply,pow_add,pow_add]
  linear_combination (R x^j * R y^j * R x^k * R y^k * harmonic l x y) * scalar k l j

theorem W_eq (S : Finset R3) (a : R3 → ℝ) (d j : ℕ) (hj : j ≤ d/2) :
    W S a (d-2*j) j =
      ∑ n ∈ Ico j (d/2+1), coeffTerm n (d-2*n) j * weight S a n (d-2*n) := by
  set m := d-2*j
  rw [sum_Ico_eq_sum_range,show d/2+1-j=m/2+1 by omega]
  simp only [W,M,weight,mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext x
    rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hg : 0 < g m := by unfold g; positivity
  calc
    _ = (a x * a y) * ((w m j / g m * (R x^j * R y^j)) * P m x y) := by
      rw [P_comm]
      change _ = _ * (_ * (g m * ⟪x,y⟫_ℝ^m))
      unfold R
      field_simp
    _ = _ := by
      rw [expand]
      simp only [Finset.sum_apply,mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have h : 2*k+(m-2*k)=m := by omega
      have he := weighted_Z k (m-2*k) j x y
      rw [h] at he
      rw [show d-2*(j+k)=m-2*k by omega,he]
      ring

theorem total_eq (S : Finset R3) (a : R3 → ℝ) (d : ℕ) :
    total S a d = ∑ n ∈ range (d/2+1), coeff n (d-2*n) * weight S a n (d-2*n) := by
  unfold total
  simp only [coeff,sum_mul]
  refine Eq.trans (sum_congr rfl fun j hj => W_eq S a d j (Nat.le_of_lt_succ (mem_range.mp hj))) ?_
  apply sum_comm' (f := fun j n => coeffTerm n (d-2*n) j * weight S a n (d-2*n))
  simp only [mem_range,mem_Ico]
  intros
  omega

end Strichartz.Free.Gauss.Zonal
