module

public import Strichartz.SignPlaneLarge
import all Strichartz.SignPlaneLarge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The signed projection matrix bound for all radial and angular indices.
The Schur comparison applies to arbitrary complex coefficients. -/
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace Strichartz.Projection.Schur

def V (p : ℝ) (l i j : ℕ) := C l i * entry p l i j / (√(C l i) * √(C l j))
def U (n l i j : ℕ) := √(b (n-i) * b (n-j)) * V q l i j
def form (n l : ℕ) (a : ℕ → ℂ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), U n l i j * (conj (a i) * a j).re

theorem V_diag (p : ℝ) (l i : ℕ) : V p l i i = entry p l i i := by
  rw [V,mul_self_sqrt (C_pos _ _).le,mul_div_cancel_left₀ _ (C_pos _ _).ne']

theorem V_comm (p : ℝ) (l i j : ℕ) : V p l i j = V p l j i := by
  rw [V,V,entry_comm,mul_comm (√(C l i))]

private def D (n l i : ℕ) := √(b (n-i) / C l i)
private theorem D_sq (n l i : ℕ) : D n l i ^ 2 = b (n-i) / C l i :=
  sq_sqrt (div_nonneg (b_pos _).le (C_pos _ _).le)

private theorem normalize (n l i j : ℕ) :
    U n l i j = C l i * entry q l i j * D n l i * D n l j := by
  rw [U,V,D,D,sqrt_div (b_pos _).le,sqrt_div (b_pos _).le,sqrt_mul (b_pos _).le]
  ring

private theorem schur_point {a b x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * (a*b) ≤ y*(a^2/x) + x*(b^2/y) := by
  field_simp
  linarith only [sq_nonneg (a*y-b*x)]

private def row (n l : ℕ) (v : ℕ → ℝ) (a : ℕ → ℂ) (i j : ℕ) :=
  m*C l i*entry q l i j*v j*((D n l i*‖a i‖)^2/v i)

private theorem point {n l : ℕ} {v : ℕ → ℝ} (hv : Witness n l v) (a : ℕ → ℂ)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    2*m*(U n l i j * (conj (a i)*a j).re) ≤ row n l v a i j + row n l v a j i := by
  have hn : (conj (a i)*a j).re ≤ ‖a i‖ * ‖a j‖ := by
    simpa only [norm_mul,RCLike.norm_conj] using Complex.re_le_norm (conj (a i)*a j)
  have hp := mul_nonneg (C_pos l i).le (entry_q l i j)
  have hs : 0 ≤ U n l i j := by
    rw [normalize]
    exact mul_nonneg (mul_nonneg hp (sqrt_nonneg _)) (sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hs)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) m_pos.le)).trans ?_
  have h := mul_le_mul_of_nonneg_left
    (schur_point (a := D n l i * ‖a i‖) (b := D n l j * ‖a j‖)
      (hv i hi).1 (hv j hj).1) (mul_nonneg m_pos.le hp)
  rw [normalize,row,row,mul_assoc m (C l j),← entry_comm q l i j]
  linarith only [h]

private theorem total {n l : ℕ} {v : ℕ → ℝ} (hv : Witness n l v) (a : ℕ → ℂ)
    {i : ℕ} (hi : i ≤ n) :
    (∑ j ∈ range (n+1), row n l v a i j) ≤ charge i l * ‖a i‖^2 := by
  have he : (∑ j ∈ range (n+1), row n l v a i j) =
      (m * b (n-i) * ∑ j ∈ range (n+1), entry q l i j * v j) * (‖a i‖^2 / v i) := by
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [row,mul_pow,D_sq]
    have hp := C_pos l i
    have hq := (hv i hi).1
    field_simp
  rw [he]
  refine (mul_le_mul_of_nonneg_right (hv i hi).2
    (div_nonneg (sq_nonneg _) (hv i hi).1.le)).trans_eq ?_
  rw [mul_assoc,mul_div_cancel₀ _ (hv i hi).1.ne']

theorem matrix_bound {n l : ℕ} (hn : 0 < n+l) (a : ℕ → ℂ) :
    m * form n l a ≤ ∑ i ∈ range (n+1), charge i l * ‖a i‖^2 := by
  obtain ⟨v,hv⟩ := witness_exists hn
  have h : 2*m*form n l a ≤
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (row n l v a i j + row n l v a j i) := by
    unfold form
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj =>
      point hv a (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun i j => row n l v a j i)] at h
  have hr := sum_le_sum (s := range (n+1))
    (fun i hi => total hv a (Nat.le_of_lt_succ (mem_range.mp hi)))
  linarith only [h,hr]

theorem ground (a : ℕ → ℂ) : form 0 0 a = ‖a 0‖^2 := by
  simp [form,U,V_diag,entry,atom,b,Complex.sq_norm,Complex.normSq_apply]

end Strichartz.Projection.Schur
