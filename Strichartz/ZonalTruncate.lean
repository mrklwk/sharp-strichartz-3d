module

public import Strichartz.ZonalSpan
import all Strichartz.ZonalSpan
public import Strichartz.ZonalPositive
import all Strichartz.ZonalPositive

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A finite projection on the grid that preserves all moments through
a chosen degree and annihilates every higher homogeneous moment through 27. -/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal

open Polynomial in
private def truncateAt (N : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  (∑ j ∈ range (N+1), lcoeff ℝ j).comp recover.choose

open Polynomial in
private theorem trunc_eval (N : ℕ) (p : ℝ[X]) :
    truncateAt N (fun t => p.eval t) = ∑ j ∈ range (N+1), p.coeff j := by
  change (∑ j ∈ range (N+1), lcoeff ℝ j) ((recover.choose ∘ₗ realize) p) = _
  rw [recover.choose_spec,LinearMap.sum_apply]
  rfl

private theorem trunc_low (N : ℕ) (f : R3 → ℝ) (hf : Poly f N) (x : R3) :
    truncateAt N (fun t => f (t • x)) = f x := by
  obtain ⟨p,hp,he⟩ := hf 0 x
  simp only [zero_add] at he
  have h := he 1
  rw [one_smul,Polynomial.eval_eq_sum_range' (show p.natDegree < N+1 by omega)] at h
  simp only [one_pow,mul_one] at h
  simp_rw [he]
  exact (trunc_eval N p).trans h.symm

open Polynomial in
private theorem trunc_high (N d : ℕ) (hn : N < d) (f : R3 → ℝ)
    (hh : ∀ (x : R3) (t : ℝ), f (t • x) = t^d * f x) (x : R3) :
    truncateAt N (fun t => f (t • x)) = 0 := by
  have he : (fun t : ℝ => f (t • x)) = (fun t => eval t (C (f x) * X^d)) := by
    ext t
    rw [hh,eval_mul,eval_C,eval_pow,eval_X,mul_comm]
  rw [he,trunc_eval]
  exact sum_eq_zero fun i hi => by
    rw [mem_range] at hi
    rw [coeff_C_mul_X_pow,if_neg (show i ≠ d by omega)]

private theorem interpolate :
    ∃ q : R3 → R3 → ℝ, ∀ f : R3 → ℝ, Poly f 27 → ∀ x : R3,
      f x = ∑ y ∈ grid, q x y * f y := by
  choose q hq using fun x => compress_grid {x} (fun _ => 1)
  refine ⟨fun x y => (q x y).re,fun f hf x => ?_⟩
  simpa only [sum_singleton,one_mul,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using congrArg Complex.re (hq x f hf)

theorem truncate_grid (S : Finset R3) (z : R3 → ℂ) (N : ℕ) (hn : N ≤ 27) :
    ∃ b : R3 → ℂ, (∀ f : R3 → ℝ, Poly f N →
      (∑ x ∈ S, z x * (f x:ℂ)) = ∑ y ∈ grid, b y * (f y:ℂ)) ∧
      ∀ d : ℕ, N < d → ∀ f : R3 → ℝ, Poly f 27 →
        (∀ (x : R3) (t : ℝ), f (t • x) = t^d * f x) → (∑ y ∈ grid, b y * (f y:ℂ)) = 0 := by
  obtain ⟨q,hq⟩ := interpolate
  let b := fun y => ∑ x ∈ S, z x * ↑(truncateAt N (fun t => q (t • x) y))
  have hs (f : R3 → ℝ) (hf : Poly f 27) :
      (∑ x ∈ S, z x * ↑(truncateAt N (fun t => f (t • x)))) =
        ∑ y ∈ grid, b y * (f y:ℂ) := by
    unfold b
    simp only [sum_mul]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    have he : (fun t : ℝ => f (t • x)) =
        ∑ y ∈ grid, f y • (fun t : ℝ => q (t • x) y) := by
      ext t
      rw [hq f hf]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [he,map_sum,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_smul,smul_eq_mul,Complex.ofReal_mul]
    ring
  refine ⟨b,fun f hf => ?_,fun d hd f hf hh => ?_⟩
  · have hp : Poly f 27 := by
      intro x v
      obtain ⟨p,hp,he⟩ := hf x v
      exact ⟨p,hp.trans hn,he⟩
    rw [← hs f hp]
    exact sum_congr rfl fun x _ => by rw [trunc_low N f hf x]
  · rw [← hs f hf]
    exact sum_eq_zero fun x _ => by rw [trunc_high N d hd f hh x,Complex.ofReal_zero,mul_zero]


open Polynomial in
private theorem dot_power {d : ℕ} (hd : d ≤ 27) (y : R3) :
    Poly (fun x : R3 => ⟪x,y⟫_ℝ ^ d) 27 := by
  intro x v
  refine ⟨(C ⟪x,y⟫_ℝ + X * C ⟪v,y⟫_ℝ)^d,?_,fun t => ?_⟩
  · have h : (C ⟪x,y⟫_ℝ + X * C ⟪v,y⟫_ℝ).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp only [natDegree_C,zero_le_one])
        (natDegree_mul_le.trans (by simp only [natDegree_X,natDegree_C,add_zero,le_refl]))
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left d h).trans (by simpa)
  · simp only [inner_add_left,real_inner_smul_left,eval_pow,eval_add,eval_mul,eval_C,eval_X]

theorem truncate_moments (S : Finset R3) (z : R3 → ℂ) (N : ℕ) (hn : N ≤ 27) :
    ∃ b : R3 → ℂ, (∀ f : R3 → ℝ, Poly f N →
      (∑ x ∈ S, z x * (f x:ℂ)) = ∑ y ∈ grid, b y * (f y:ℂ)) ∧
      ∀ d : ℕ, N < d → d ≤ 27 →
        Tensor.G grid (fun x => (b x).re) d + Tensor.G grid (fun x => (b x).im) d = 0 := by
  obtain ⟨b,hb,hh⟩ := truncate_grid S z N hn
  refine ⟨b,hb,fun d hd he => ?_⟩
  have hz (y : R3) : (∑ x ∈ grid, b x * ↑(⟪x,y⟫_ℝ ^ d)) = 0 :=
    hh d hd _ (dot_power he y) (fun x t => by rw [real_inner_smul_left,mul_pow])
  have hG (a : R3 → ℝ) (ha : ∀ y : R3, (∑ x ∈ grid, a x * ⟪x,y⟫_ℝ ^ d) = 0) :
      Tensor.G grid a d = 0 := by
    simp only [Tensor.G,Tensor.M,pow_zero,mul_one]
    rw [sum_comm]
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun y _ => ?_
    simp only [mul_comm (a _) (a y),mul_assoc,← mul_sum,ha,mul_zero]
  have hr (y : R3) := congrArg Complex.re (hz y)
  have hi (y : R3) := congrArg Complex.im (hz y)
  simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.zero_re,Complex.zero_im,mul_zero,sub_zero,zero_add] at hr hi
  rw [hG _ hr,hG _ hi,zero_add]

end Strichartz.Free.Gauss.Zonal
