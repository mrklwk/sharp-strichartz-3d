module

public import Strichartz.PacketExpand
import all Strichartz.PacketExpand
public import Strichartz.PacketSpaceCubic
import all Strichartz.PacketSpaceCubic
public import Strichartz.PacketCancel
import all Strichartz.PacketCancel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Grouping the cubic packet moment by output degree

Absolute convergence permits grouping the exponential and radial series
by total degree. The resulting coefficient is homogeneous of degree n
in the output variable and of joint degree n in the two input variables. -/

noncomputable section
open Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Cubic
open PacketCancel

private def degree (p : ℕ × ℕ) : ℕ := p.1 + 2*p.2

/-- The fiber of degree n consists of the pairs (n − 2j, j) for 0 ≤ j ≤ ⌊n/2⌋. -/
private def degreeEquiv (n : ℕ) : Fin (n/2 + 1) ≃ (degree ⁻¹' {n}) where
  toFun j := ⟨(n - 2*j.val, j.val), by
    change n - 2*j.val + 2*j.val = n
    omega⟩
  invFun p := ⟨p.val.2, by
    have hp : p.val.1 + 2*p.val.2 = n := p.property
    omega⟩
  left_inv _ := rfl
  right_inv p := by
    have hp : p.val.1 + 2*p.val.2 = n := p.property
    apply Subtype.ext
    apply Prod.ext
    · change n - 2*p.val.2 = p.val.1
      omega
    · rfl

def seriesBlock (x y z : ℝ) (n : ℕ) :=
  ∑ j ∈ range (n/2 + 1),
    (x^(n-2*j) / ((n-2*j).factorial : ℝ)) *
    ((y*z)^j / (j.factorial:ℝ)^2)

private theorem diagonal {f : ℕ × ℕ → ℝ} {v : ℝ} (h : HasSum f v) :
    HasSum (fun n => ∑ j ∈ range (n/2+1), f (n-2*j,j)) v := by
  have he (n : ℕ) : (∑' p : (degree ⁻¹' {n}), f p.val) =
      ∑ j ∈ range (n/2+1), f (n-2*j,j) := by
    rw [← (degreeEquiv n).tsum_eq, tsum_fintype, Finset.sum_range]
    rfl
  have hs := h.tsum_fiberwise degree
  simp_rw [he] at hs
  exact hs

def block (r t u : R3) (n : ℕ) : ℝ :=
  seriesBlock (3/10*⟪r,t+u⟫_ℝ) (‖r‖^2/10) (tripleRadial t u) n

set_option maxHeartbeats 1000000 in
private theorem series_sum (x y z : ℝ) :
    HasSum (seriesBlock x y z) (exp x * ∑' j : ℕ, (y*z)^j / (j.factorial:ℝ)^2) := by
  have h := diagonal (Tensor.product_exp x y z)
  exact h

theorem block_sum (r t u : R3) :
    HasSum (block r t u)
      (exp (3/10*⟪r,t+u⟫_ℝ) *
        ∑' j : ℕ, ((‖r‖^2/10)*tripleRadial t u)^j / (j.factorial:ℝ)^2) :=
  series_sum (3/10*⟪r,t+u⟫_ℝ) (‖r‖^2/10) (tripleRadial t u)

def row (s : Finset R3) (a : R3 → ℂ) (r : R3) (n : ℕ) :=
  ∑ t ∈ s, ∑ u ∈ s, a t * a u * ↑(block r t u n)

def component (s : Finset R3) (c : R3 → ℂ) (n : ℕ) :=
  Lens.constant * ∑ r ∈ s, (conj (weight c r) * row s (weight c) r n).re

private theorem weighted (c : R3 → ℂ) (r t u : R3) :
    (conj (weight c r) * (weight c t * weight c u)).re *
      exp (3/10*⟪r,t+u⟫_ℝ) =
    (conj (c r)*c t*c u).re * exp (-(‖r‖^2+‖t‖^2+‖u‖^2)/4 + 3/10*⟪r,t+u⟫_ℝ) := by
  rw [show -(‖r‖^2+‖t‖^2+‖u‖^2)/4 = -‖r‖^2/4 + -‖t‖^2/4 + -‖u‖^2/4 by ring]
  simp only [weight, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Real.exp_add]
  ring

theorem component_sum (s : Finset R3) (c : R3 → ℂ) :
    HasSum (component s c) (kernelThird s c) := by
  rw [kernelThird_series]
  unfold component row
  refine HasSum.mul_left _ (hasSum_sum (fun r _ => ?_))
  simp only [Finset.mul_sum, Complex.re_sum]
  refine hasSum_sum (fun t _ => hasSum_sum (fun u _ => ?_))
  have h := (block_sum r t u).mul_left (conj (weight c r) * (weight c t * weight c u)).re
  rw [← mul_assoc (_:ℝ), weighted] at h
  refine h.congr_fun (fun n => ?_)
  rw [← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

end Strichartz.Free.Gauss.Cubic
