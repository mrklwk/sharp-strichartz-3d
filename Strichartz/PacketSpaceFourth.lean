module

public import Strichartz.PacketSpaceCancel
import all Strichartz.PacketSpaceCancel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The first surviving cubic contribution

At output degree four each input must have degree two.
Tangency removes the trace of each input separately. -/

noncomputable section
open Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Cubic
open PacketCancel

def fourth (r t u : R3) : ℝ :=
  (81*⟪r,t⟫_ℝ^2*⟪r,u⟫_ℝ^2 - 108*‖r‖^2*⟪r,t⟫_ℝ*⟪r,u⟫_ℝ*⟪t,u⟫_ℝ +
    9*‖r‖^4*⟪t,u⟫_ℝ^2)/40000

private def offset4 (r t : R3) : ℝ :=
  let x := ⟪r,t⟫_ℝ
  let k : ℝ := 3/10
  let d := ‖r‖^2/100
  k^4/24*x^4 + k^2*d/2*x^2*‖t‖^2 + d^2/4*‖t‖^4

private def slope4 (r t : R3) : R3 :=
  let x := ⟪r,t⟫_ℝ
  let k : ℝ := 3/10
  let d := ‖r‖^2/100
  (k^4/6*x^3 + k^2*d*x*‖t‖^2) • r -
    (3*k^2*d/2*x^2 + 3*d^2/2*‖t‖^2) • t

private def trace4 (r t : R3) : ℝ :=
  let x := ⟪r,t⟫_ℝ
  let k : ℝ := 3/10
  let d := ‖r‖^2/100
  k^2*d/2*x^2 + d^2/4*‖t‖^2

private def removed (r t u : R3) :=
  offset4 r t + ⟪u,slope4 r t⟫_ℝ + ‖u‖^2*trace4 r t

set_option maxHeartbeats 400000 in
private theorem fourth_eq (r t u : R3) :
    block r t u 4 = fourth r t u + (removed r t u + removed r u t) := by
  norm_num only [Finset.sum_range_zero, block, seriesBlock, tripleRadial, fourth, removed,
    offset4, slope4, trace4, Finset.sum_range_succ, Nat.factorial, inner_sub_right,
    inner_add_right, real_inner_smul_right, real_inner_comm u t, real_inner_comm t r,
    real_inner_comm u r]
  ring

theorem row_four {s : Finset R3} {a : R3 → ℂ} (h₀ : ∑ u ∈ s, a u = 0)
    (h₁ : ∀ x : R3, ∑ u ∈ s, a u * ↑⟪u,x⟫_ℝ = 0)
    (h₂ : ∑ u ∈ s, a u * (↑‖u‖:ℂ)^2 = 0) (r : R3) :
    row s a r 4 = ∑ t ∈ s, ∑ u ∈ s, a t*a u * ↑(fourth r t u) := by
  have hz (t : R3) : ∑ u ∈ s, a u * (↑(removed r t u):ℂ) = 0 := by
    simp only [removed, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, mul_add,
      ← mul_assoc, sum_add_distrib, ← sum_mul, h₁, h₀, h₂, zero_mul, add_zero]
  let f := fun t u => a t*a u * (↑(removed r t u):ℂ)
  have ht : ∑ t ∈ s, ∑ u ∈ s, f t u = 0 := by
    simp only [f, mul_assoc, ← mul_sum, hz, mul_zero, sum_const_zero]
  have hf (t u) : a t * a u * ↑(block r t u 4) =
      a t*a u * ↑(fourth r t u) + (f t u + f u t) := by
    rw [fourth_eq, Complex.ofReal_add, Complex.ofReal_add, mul_add, mul_add]
    unfold f
    rw [mul_comm (a u) (a t)]
  have ht' : ∑ t ∈ s, ∑ u ∈ s, f u t = 0 := by rw [Finset.sum_comm]; exact ht
  simp only [row, hf, sum_add_distrib, ht, ht', add_zero]

theorem tangent_four {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ}
    (hγ : ‖γ‖ = 1) (s : Finset R3) (c : R3 → ℂ)
    (h : TangentZero (wave ha b p q γ) (packetSum ha b p q γ s c)) :
    component s c 4 = Lens.constant * ∑ r ∈ s, (conj (weight c r) *
      ∑ t ∈ s, ∑ u ∈ s, weight c t * weight c u * ↑(fourth r t u)).re := by
  obtain ⟨h₀,h₁,h₂⟩ := packet_cancel ha b p q hγ s c h
  simp only [component, row_four (a := weight c) h₀ h₁ h₂]

end Strichartz.Free.Gauss.Cubic
