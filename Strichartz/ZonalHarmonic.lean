module

public import Strichartz.ZonalLaplace
import all Strichartz.ZonalLaplace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The Fischer decomposition for the real packet kernel in every degree. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Zonal
open Tensor

def U (k : ℕ) : V →ₗ[ℝ] V where
  toFun f x := R x^k * f x
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem U_add (k n : ℕ) (f : V) : U (k+n) f = U k (U n f) := by
  ext x
  change R x^(k+n)*f x = R x^k*(R x^n*f x)
  rw [pow_add,mul_assoc]

@[simp] theorem U_zero (f : V) : U 0 f = f := by ext x; simp [U]

def D := (U 1).comp lap
def eig (k d : ℕ) : ℝ := (4*k+4*d+2)*(k:ℝ)
def Hom (d : ℕ) (f : V) : Prop :=
  ∀ k, D (U k f) = U k (D f) + eig k d • U k f

theorem Hom.smul {d : ℕ} {f : V} (h : Hom d f) (c : ℝ) : Hom d (c • f) := by
  intro k
  rw [map_smul,map_smul,h,smul_add,map_smul,map_smul,smul_comm c]

theorem Hom.sub {d : ℕ} {f g : V} (h : Hom d f) (h' : Hom d g) : Hom d (f-g) := by
  intro k
  rw [map_sub,map_sub,h,h',map_sub,map_sub,smul_sub]
  abel

theorem Hom.sum {d : ℕ} {s : Finset ℕ} {f : ℕ → V} (h : ∀ n ∈ s, Hom d (f n)) :
    Hom d (∑ n ∈ s, f n) := by
  intro k
  simp only [map_sum,Finset.smul_sum,← sum_add_distrib]
  exact sum_congr rfl fun n hn => h n hn k

theorem Hom.raise {d : ℕ} {f : V} (h : Hom d f) (n : ℕ) : Hom (2*n+d) (U n f) := by
  intro k
  rw [← U_add,h (k+n),h n,map_add,map_smul,← U_add,← U_add,add_assoc,← add_smul]
  congr 2
  unfold eig
  push_cast
  ring

def P (d : ℕ) (y : R3) : V := g d • (fun x : R3 => ⟪x,y⟫_ℝ^d)

theorem D_power (d : ℕ) (x y : R3) :
    D (fun z : R3 => ⟪z,y⟫_ℝ^d) x = R x*(d2 d ⟪x,y⟫_ℝ*R y) := by
  have h := lap_power 0 d x y
  simp only [d1,Nat.cast_zero,zero_mul,pow_zero,one_mul,zero_add,mul_zero] at h
  change R x^1 * lap (fun z : R3 => ⟪z,y⟫_ℝ^d) x = _
  rw [pow_one,h]

theorem P_hom (d : ℕ) (y : R3) : Hom d (P d y) := by
  apply Hom.smul
  intro k
  ext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change R x^1 * lap (fun z => R z^k * ⟪z,y⟫_ℝ^d) x =
    R x^k * D (fun z : R3 => ⟪z,y⟫_ℝ^d) x + eig k d*(R x^k*⟪x,y⟫_ℝ^d)
  rw [lap_power,D_power,pow_one]
  unfold eig
  linear_combination (4*(k:ℝ)+4*d+2)*⟪x,y⟫_ℝ^d*d1_mul k (R x)

theorem DP (d : ℕ) (y : R3) : D (P (d+2) y) = (R y/4) • U 1 (P d y) := by
  unfold P
  rw [map_smul,map_smul]
  ext x
  simp only [Pi.smul_apply,smul_eq_mul,D_power]
  change g (d+2) * _ = R y / 4 * (g d * (R x^1 * ⟪x,y⟫_ℝ ^ d))
  simp only [g,d2,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    pow_succ]
  field_simp
  ring

def beta : ℕ → ℕ → ℝ
  | 0,_ => 1
  | n+1,l => beta n l / (4 * eig (n+1) l)

theorem eig_pos (n l : ℕ) : 0 < eig (n+1) l := by unfold eig; positivity

theorem beta_pos (n l : ℕ) : 0 < beta n l := by
  induction n with
  | zero => simp [beta]
  | succ n ih => exact div_pos ih (mul_pos (by norm_num) (eig_pos n l))

def harmonic (d : ℕ) (y : R3) : V :=
  P d y - ∑ n ∈ range (d/2),
    if _ : 2*(n+1) ≤ d then
      (beta (n+1) (d-2*(n+1)) * R y^(n+1)) • U (n+1) (harmonic (d-2*(n+1)) y)
    else 0
termination_by d
decreasing_by omega

def Z (n l : ℕ) (y : R3) : V :=
  (beta n l * R y^n) • U n (harmonic l y)

@[simp] theorem Z_zero (l : ℕ) (y : R3) : Z 0 l y = harmonic l y := by simp [Z,beta]

theorem rec_harmonic (d : ℕ) (y : R3) :
    harmonic d y = P d y - ∑ n ∈ range (d/2), Z (n+1) (d-2*(n+1)) y := by
  rw [harmonic]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [mem_range] at hn
  simp only [dif_pos (show 2*(n+1) ≤ d by omega),Z]

theorem expand (d : ℕ) (y : R3) :
    P d y = ∑ n ∈ range (d/2+1), Z n (d-2*n) y := by
  rw [sum_range_succ',Z_zero,Nat.mul_zero,Nat.sub_zero,rec_harmonic]
  abel

theorem harmonic_hom (d : ℕ) (y : R3) : Hom d (harmonic d y) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rw [rec_harmonic]
    refine (P_hom d y).sub (Hom.sum fun n hn => ?_)
    rw [mem_range] at hn
    have h := (ih (d-2*(n+1)) (by omega)).raise (n+1)
    rw [Nat.add_sub_of_le (by omega : 2*(n+1) ≤ d)] at h
    exact h.smul _

theorem Z_eigen_aux (n l : ℕ) (y : R3) (h : D (harmonic l y) = 0) :
    D (Z n l y) = eig n l • Z n l y := by
  rw [Z,map_smul,harmonic_hom l y n,h,map_zero,zero_add,smul_comm]

theorem Z_succ (n l : ℕ) (y : R3) :
    eig (n+1) l • Z (n+1) l y = (R y/4) • U 1 (Z n l y) := by
  rw [Z,Z,beta,pow_succ,show U (n+1) (harmonic l y) = U 1 (U n (harmonic l y)) by
      rw [Nat.add_comm,U_add],map_smul,smul_smul,smul_smul]
  congr 1
  have h := eig_pos n l
  field_simp

theorem D_harmonic (d : ℕ) (y : R3) : D (harmonic d y) = 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rw [rec_harmonic,map_sub,map_sum,sub_eq_zero]
    match d with
    | 0 | 1 =>
      ext x
      simp only [P,map_smul,Pi.smul_apply,D_power]
      simp [d2]
    | d+2 =>
      rw [DP,expand d,map_sum,Finset.smul_sum,show (d+2)/2 = d/2+1 by omega]
      refine sum_congr rfl fun n hn => ?_
      rw [show d+2-2*(n+1) = d-2*n by omega,Z_eigen_aux n.succ _ y (ih _ (by omega)),Z_succ]

theorem Z_eigen (n l : ℕ) (y : R3) : D (Z n l y) = eig n l • Z n l y :=
  Z_eigen_aux n l y (D_harmonic l y)

theorem Z_apply (n l : ℕ) (y x : R3) :
    Z n l y x = beta n l * R y^n * (R x^n * harmonic l y x) := rfl

theorem P_comm (d : ℕ) (x y : R3) : P d x y = P d y x := by
  simp only [P,Pi.smul_apply,real_inner_comm x y]

theorem harmonic_comm (d : ℕ) (x y : R3) : harmonic d x y = harmonic d y x := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rw [rec_harmonic d x,rec_harmonic d y,Pi.sub_apply,Pi.sub_apply,Finset.sum_apply,Finset.sum_apply,P_comm]
    congr 1
    apply sum_congr rfl
    intro n hn
    rw [mem_range] at hn
    rw [Z_apply,Z_apply,ih _ (by omega)]
    ring

end Strichartz.Free.Gauss.Zonal
