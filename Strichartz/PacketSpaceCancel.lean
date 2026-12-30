module

public import Strichartz.PacketSpaceDegree
import all Strichartz.PacketSpaceDegree

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Vanishing of the cubic coefficients below degree four

For degrees zero through three the cubic polynomial splits into a
function affine in the second input plus its transpose. Both parts
vanish once the zeroth and first packet moments cancel. -/

noncomputable section
open Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Cubic
open PacketCancel

private def offset (n : ℕ) (r t : R3) : ℝ :=
  let x := ⟪r,t⟫_ℝ
  let k : ℝ := 3/10
  let d := ‖r‖^2/100
  match n with
  | 0 => 1/2
  | 1 => k*x
  | 2 => k^2/2*x^2 + d*‖t‖^2
  | _ => k^3/6*x^3 + k*d*x*‖t‖^2

private def slope (n : ℕ) (r t : R3) : R3 :=
  let x := ⟪r,t⟫_ℝ
  let k : ℝ := 3/10
  let d := ‖r‖^2/100
  match n with
  | 0 => 0
  | 1 => 0
  | 2 => (k^2/2*x) • r - (3*d/2) • t
  | _ => (k^3/2*x^2 + k*d*‖t‖^2) • r - (3*k*d*x) • t

set_option maxHeartbeats 800000 in
private theorem split_low {n : ℕ} (hn : n < 4) (r t u : R3) :
    block r t u n =
      (offset n r t + ⟪u,slope n r t⟫_ℝ) + (offset n r u + ⟪t,slope n r u⟫_ℝ) := by
  have hi (x y z : R3) (a b : ℝ) :
      ⟪x,a • y-b • z⟫_ℝ = a*⟪x,y⟫_ℝ-b*⟪x,z⟫_ℝ := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  interval_cases n <;>
    dsimp only [block,seriesBlock,tripleRadial,offset,slope] <;>
    norm_num only [Finset.sum_range_zero, inner_zero_right, Finset.sum_range_succ,
      Nat.factorial, hi, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_comm u t, real_inner_comm t r, real_inner_comm u r] <;> ring
  erw [hi u r t,hi t r u]
  rw [real_inner_comm t u]
  ring

theorem row_low {s : Finset R3} {a : R3 → ℂ} (h₀ : ∑ u ∈ s, a u = 0)
    (h₁ : ∀ x : R3, ∑ u ∈ s, a u * ↑⟪u,x⟫_ℝ = 0)
    (r : R3) {n : ℕ} (hn : n < 4) : row s a r n = 0 := by
  have hz (A : ℝ) (v : R3) :
      ∑ u ∈ s, a u * (↑(A+⟪u,v⟫_ℝ):ℂ) = 0 := by
    simp only [Complex.ofReal_add, mul_add, sum_add_distrib, ← sum_mul, h₁, h₀, zero_mul, add_zero]
  let f := fun t u => a t*a u * (↑(offset n r t + ⟪u,slope n r t⟫_ℝ):ℂ)
  have ht : ∑ t ∈ s, ∑ u ∈ s, f t u = 0 := by
    simp only [f, mul_assoc, ← mul_sum, hz, mul_zero, sum_const_zero]
  have hf (t u) : a t * a u * ↑(block r t u n) = f t u + f u t := by
    rw [split_low hn, Complex.ofReal_add, mul_add]
    unfold f
    rw [mul_comm (a u) (a t)]
  simp only [row, hf, sum_add_distrib]
  rw [ht, zero_add, Finset.sum_comm]
  exact ht

theorem tangent_component_zero {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ}
    (hγ : ‖γ‖ = 1) (s : Finset R3) (c : R3 → ℂ)
    (h : TangentZero (wave ha b p q γ) (packetSum ha b p q γ s c))
    {n : ℕ} (hn : n < 4) : component s c n = 0 := by
  obtain ⟨h₀,h₁,-⟩ := packet_cancel ha b p q hγ s c h
  have hr (r) := row_low (a := weight c) h₀ h₁ r hn
  simp [component, hr]

theorem tangent_cubic_sum {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ}
    (hγ : ‖γ‖ = 1) (s : Finset R3) (c : R3 → ℂ)
    (h : TangentZero (wave ha b p q γ) (packetSum ha b p q γ s c)) :
    HasSum (fun n => component s c (n+4)) (kernelThird s c) := by
  rw [hasSum_nat_add_iff, Finset.sum_eq_zero (fun i hi =>
    tangent_component_zero ha b p q hγ s c h (mem_range.mp hi)), add_zero]
  exact component_sum s c

end Strichartz.Free.Gauss.Cubic
