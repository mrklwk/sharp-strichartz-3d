module

public import Strichartz.PacketNormalTrace
import all Strichartz.PacketNormalTrace
public import Strichartz.PacketCurvature
import all Strichartz.PacketCurvature

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The normalized four-dimensional tangent frame

The three centered coordinate functions and the centered squared radius
are orthonormal for the probability density of the reference Gaussian. -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Frame

private theorem frame_single (a b : ℝ) (q : R3) (i : Option Ix) :
    ∃ A B : ℂ, ∃ L : R3 →L[ℝ] ℂ, ∀ x : R3,
      Phi (field a b q) i x = A * (↑‖x‖:ℂ)^2 + L x + B := by
  let P := fun u : R3 => Complex.ofRealCLM.comp (innerSL ℝ u)
  have hP (u x : R3) : P u x = (↑⟪u,x⟫_ℝ:ℂ) := rfl
  cases i with
  | none =>
    refine ⟨(↑(scale b):ℂ)^2*(↑a)^2/↑(√6:ℝ),
      ((↑(scale b):ℂ)^2*(↑‖q‖)^2 - 3)/↑(√6:ℝ),
      (2*(↑(scale b):ℂ)^2*↑a/↑(√6:ℝ)) • P q, fun x => ?_⟩
    change R (field a b q x) / (↑(√6:ℝ):ℂ) = _
    rw [R, sq, field, ← Complex.ofReal_pow, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, real_inner_comm q x, _root_.smul_apply,
      smul_eq_mul, hP]
    push_cast
    ring
  | some i =>
    refine ⟨0,↑(scale b) * X (e i) q, ((↑(scale b):ℂ)*↑a) • P (e i), fun x => ?_⟩
    simp only [Phi, field, X, real_inner_smul_right, inner_add_right, Complex.ofReal_mul,
      Complex.ofReal_add, _root_.smul_apply, smul_eq_mul, hP]
    ring

theorem frame_span (a b : ℝ) (q : R3) (w : Option Ix → ℂ) :
    ∃ A B : ℂ, ∃ L : R3 →L[ℝ] ℂ, ∀ x : R3,
      (∑ i, w i * Phi (field a b q) i x) = A * (↑‖x‖:ℂ)^2 + L x + B := by
  choose A B L hL using frame_single a b q
  refine ⟨∑ i, w i * A i, ∑ i, w i * B i, ∑ i, w i • L i, fun x => ?_⟩
  simp only [hL, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem basis_dot (i j : Ix) : X (e i) (e j) = if i = j then 1 else 0 := by
  have h (u v : ℝ) : ⟪u,v⟫_ℝ = v*u := rfl
  fin_cases i <;> fin_cases j <;> simp [X, e, coord, WithLp.prod_inner_apply, WithLp.prod_norm_eq_of_L2, h]

variable {g v : H} {F : R3 → R3} {L : ℂ}

theorem normal_pair_dot (h : Normal (pair g g) F 1 L 0) (u v : R3) :
    (∫ x, pair g g x * (X u (F x) * X v (F x))) = X u v := by
  have ht (y) : (∫ x, pair g g x * X y (F x)^2) = sq y := by
    rw [h.two]
    simp [X]
  have hp (x) :
      pair g g x * (X u (F x) * X v (F x)) =
        (pair g g x * X (u+v) (F x)^2 - pair g g x * X (u-v) (F x)^2)/4 := by
    rw [X_add, X_sub]
    ring
  simp only [hp]
  erw [integral_div, integral_sub (h.integ (u+v) 2 (by decide)) (h.integ (u-v) 2 (by decide)),
    ht, ht]
  rw [sq_add_X, sq_sub_X]
  ring

private theorem frame_conj (F : R3 → R3) (i : Option Ix) (x : R3) :
    conj (Phi F i x) = Phi F i x := by
  cases i <;> simp only [Phi, R, sq, X, map_div₀, map_sub, map_pow, map_ofNat,
    Complex.conj_ofReal]

theorem frame_orth (h : Normal (pair g g) F 1 L 0)
    (hcross : ∀ u, (∫ x, pair g g x * (X u (F x) * R (F x))) = 0)
    (hradial : (∫ x, pair g g x * (R (F x) * R (F x))) = 6)
    (i j : Option Ix) :
    (∫ x, (↑(‖g x‖^2):ℂ) * (Phi F i x * conj (Phi F j x))) =
      if i = j then 1 else 0 := by
  have hp (x) : (↑(‖g x‖^2):ℂ) = pair g g x := by
    rw [pair, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  simp only [frame_conj, hp]
  have hcr (u : R3) :
      (∫ x, pair g g x * (X u (F x) * (R (F x) / (↑(√6:ℝ):ℂ)))) = 0 := by
    simp only [← mul_div_assoc]
    erw [integral_div, hcross, zero_div]
  cases i <;> cases j
  · simp only [Phi, div_mul_div_comm, if_true]
    simp only [← mul_div_assoc]
    erw [integral_div, hradial, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    norm_num
  · simp only [Phi, mul_comm (R _ / _), hcr, reduceCtorEq, if_false]
  · simp only [Phi, hcr, reduceCtorEq, if_false]
  · simp only [Phi, normal_pair_dot h, basis_dot, Option.some.injEq]

theorem frame_column (hg : Gaussian g) (hc : Curvature g v) (a b : ℝ) (q : R3)
    (h : Normal (pair g g) (field a b q) 1 L 0)
    (hcross : ∀ u, (∫ x, pair g g x * (X u (field a b q x) * R (field a b q x))) = 0)
    (hradial : (∫ x, pair g g x * (R (field a b q x) * R (field a b q x))) = 6) :
    ∑ i, ‖∫ x, pair v g x * (Phi (field a b q) i x * Phi (field a b q) none x)‖^2 ≤ 1 :=
  curvature_column hg hc _ (frame_span a b q) (frame_orth h hcross hradial) none

theorem frame_orth_normal (h : Normal (pair g g) F 1 L 0) (i j : Option Ix) :
    (∫ x, (↑(‖g x‖^2):ℂ) * (Phi F i x * conj (Phi F j x))) =
      if i = j then 1 else 0 := by
  refine frame_orth h ?_ ?_ i j
  · intro u
    rw [h.cross]
    simp [X]
  · rw [h.radial]
    simp [sq]

theorem frame_column_normal (hg : Gaussian g) (hc : Curvature g v) (a b : ℝ) (q : R3)
    (h : Normal (pair g g) (field a b q) 1 L 0) :
    ∑ i, ‖∫ x, pair v g x * (Phi (field a b q) i x * Phi (field a b q) none x)‖^2 ≤ 1 :=
  curvature_column hg hc _ (frame_span a b q) (frame_orth_normal h) none

end Strichartz.Free.Gauss.Frame
