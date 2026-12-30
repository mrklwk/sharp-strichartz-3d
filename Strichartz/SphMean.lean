module

public import Strichartz.SphMeanIntegral
import all Strichartz.SphMeanIntegral
public import Strichartz.SphBase
import all Strichartz.SphBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Exact moments of the spherical mean

Rotations force the even moments to be radial homogeneous polynomials.
The finite Gram representation lets the operator D pass through the
average without differentiating under an integral. Applying D gives
the moment recurrence in dimension three.
-/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Zonal
open Tensor

private theorem avg_same_norm (d : ℕ) {x y : R3} (h : ‖x‖ = ‖y‖) :
    avg (P d x) = avg (P d y) := by
  obtain ⟨L,hL⟩ : ∃ L : R3 ≃ₗᵢ[ℝ] R3, L x = y := ⟨_,Submodule.reflection_sub h⟩
  subst y
  have hc : Continuous (P d (L x)) := by
    change Continuous (fun z : R3 => g d * ⟪z,L x⟫_ℝ^d)
    fun_prop
  have he : P d x = P d (L x) ∘ L := by
    ext z
    simp only [P,Function.comp_apply,Pi.smul_apply,L.inner_map_map]
  exact (congrArg avg he).trans (avg_isometry L hc)

private theorem avg_odd {d : ℕ} (hd : Odd d) (x : R3) : avg (P d x) = 0 := by
  have he : P d (-x) = -P d x := by
    ext z
    simp only [P,Pi.smul_apply,Pi.neg_apply,inner_neg_right,hd.neg_pow,smul_neg]
  have h := avg_same_norm d (norm_neg x)
  rw [he,map_neg] at h
  linarith

private theorem avg_radial (n : ℕ) (x : R3) :
    avg (P (2*n) x) = avg (P (2*n) (axis 0)) * R x^n := by
  have h : ‖‖x‖ • axis 0‖ = ‖x‖ := by simp [norm_smul,Spherical.axis_norm]
  have he : P (2*n) (‖x‖ • axis 0) = R x^n • P (2*n) (axis 0) := by
    ext z
    simp only [P,Pi.smul_apply,smul_eq_mul,real_inner_smul_right,mul_pow,R,pow_mul]
    ring
  rw [← avg_same_norm (2*n) h,he,map_smul,smul_eq_mul,mul_comm]

private theorem avg_commute (d : ℕ) (x : R3) :
    D (fun z => avg (P d z)) x = avg (fun z => D (P d z) x) := by
  obtain ⟨ι,hi,F,hF⟩ := gramP d
  let q : ι → V := fun i z => F z i
  have h (z : R3) : P d z = ∑ i, q i z • q i := by
    ext w
    rw [hF,Finset.sum_apply]
    rfl
  have h₁ : (fun z => avg (P d z)) = ∑ i, avg (q i) • q i := by
    ext z
    rw [h,map_sum,Finset.sum_apply]
    exact sum_congr rfl fun i _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  have h₂ : (fun z => D (P d z) x) = ∑ i, D (q i) x • q i := by
    ext z
    rw [h,map_sum,Finset.sum_apply,Finset.sum_apply]
    exact sum_congr rfl fun i _ => by rw [map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
      smul_eq_mul,mul_comm]
  rw [h₁,h₂,map_sum,map_sum,Finset.sum_apply]
  exact sum_congr rfl fun i _ => by
    rw [map_smul,Pi.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

private theorem avg_lower (d : ℕ) (x : R3) :
    D (fun z => avg (P (d+2) z)) x = (R x / 4) * avg (P d x) := by
  have he : (fun z => D (P (d+2) z) x) = (R x / 4) • U 1 (P d x) := by
    ext z
    rw [DP]
    change R z / 4 * (R x^1*P d z x) = R x / 4 * (R z^1*P d x z)
    rw [P_comm d z x]
    ring
  rw [avg_commute,he,map_smul,avg_U,smul_eq_mul]

private theorem avg_eigen (n : ℕ) (x : R3) :
    D (fun z => avg (P (2*n) z)) x = eig n 0 * avg (P (2*n) x) := by
  have hz : D (P 0 0) = 0 := by
    simpa only [rec_harmonic 0 0,Nat.zero_div,range_zero,sum_empty,sub_zero] using D_harmonic 0 0
  have hr := P_hom 0 0 n
  rw [hz,map_zero,zero_add] at hr
  have he : (fun z => avg (P (2*n) z)) = avg (P (2*n) (axis 0)) • U n (P 0 0) := by
    ext z
    rw [avg_radial]
    change _ = _ * (R z^n * P 0 0 z)
    simp [P,g]
  have hh : D (fun z => avg (P (2*n) z)) = eig n 0 • (fun z => avg (P (2*n) z)) := by
    rw [he,map_smul,hr,smul_comm]
  exact congrFun hh x

private theorem avg_even (n : ℕ) (x : R3) :
    avg (P (2*n) x) = (1/4:ℝ)^n / ((2*n+1).factorial:ℝ) * R x^n := by
  induction n with
  | zero =>
    have h : P 0 x = fun _ => 1 := by ext z; simp [P,g]
    simp [h,avg_one]
  | succ n ih =>
    apply mul_left_cancel₀ (eig_pos n 0).ne'
    rw [← avg_eigen,show 2*(n+1) = 2*n+2 by omega,avg_lower,ih]
    rw [Nat.factorial_succ (2*n+2),Nat.factorial_succ (2*n+1)]
    unfold eig
    push_cast
    rw [pow_succ,pow_succ]
    field_simp
    ring

theorem avg_P (d : ℕ) (x : R3) : avg (P d x) =
    if d % 2 = 0 then (1/4:ℝ)^(d/2) / ((d+1).factorial:ℝ) * R x^(d/2) else 0 := by
  split
  next h =>
    have hm := avg_even (d/2) x
    rw [show 2*(d/2) = d by omega] at hm
    exact hm
  next h => exact avg_odd (Nat.odd_iff.mpr (by omega)) x

def sphereMean : SphereMean := ⟨avg,avg_U,avg_P⟩

end Strichartz.Free.Gauss.Zonal
