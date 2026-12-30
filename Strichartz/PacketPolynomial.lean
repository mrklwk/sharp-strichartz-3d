module

public import Strichartz.PacketHessian
import all Strichartz.PacketHessian
public import Strichartz.PacketJoint
import all Strichartz.PacketJoint
public import Strichartz.PacketSpaceFourth
import all Strichartz.PacketSpaceFourth

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A sufficient family of finite polynomial inequalities

All quantities inside the test are finite expressions in real coordinates.
The degree cutoff and the finite set are arbitrary. No integration, choice of
Gaussian, or numerical approximation enters this test. -/
noncomputable section
open Real Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.PolynomialTest
open Tensor PacketCancel

variable (S : Finset R3) (z : R3 → ℂ)

def mass (N : ℕ) : ℝ :=
  ∑ n ∈ range (N+1), (G S (fun x => (z x).re) n + G S (fun x => (z x).im) n)

def second (N : ℕ) : ℝ :=
  ∑ n ∈ range (N+1), (total S (fun x => (z x).re) n + total S (fun x => (z x).im) n)

def cubic (N : ℕ) : ℝ :=
  ∑ n ∈ range (N+1), ∑ r ∈ S, (conj (z r) * Cubic.row S z r n).re

def column : ℝ :=
  (∑ i, ‖∑ r ∈ S, conj (z r) * Frame.X (Frame.e i) r * Frame.sq r‖^2)/80 +
  ‖∑ r ∈ S, conj (z r) * (Frame.sq r)^2‖^2/960

def remainder (m Q : ℝ) := 4459/10000*m + 86/1000*(3/5) - 9/8*Q

def Valid (m Q B : ℝ) : Prop :=
  0 ≤ remainder m Q ∧ (172/1000*B)^2 ≤ m * (remainder m Q)^2

def Tests : Prop :=
  ∀ (S : Finset R3) (z : R3 → ℂ) (N : ℕ), 4 ≤ N →
    Cancel S (fun x => (z x).re) → Cancel S (fun x => (z x).im) →
    column S z ≤ 3/5 → 2 < mass S z N ∧ mass S z N < 809/191 →
      (172/1000*cubic S z N)^2 ≤ mass S z N * (remainder (mass S z N) (second S z N))^2

theorem Valid.le {m Q B : ℝ} (h : Valid m Q B) (hm : 0 ≤ m) :
    9/8*√m*Q + 172/1000*|B| ≤ √m*(4459/10000*m+86/1000*(3/5)) := by
  have h₁ : 172/1000*|B| ≤ √m*remainder m Q := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg (sqrt_nonneg _) h.1)).mp
    rw [mul_pow,sq_abs,mul_pow,Real.sq_sqrt hm,← mul_pow]
    exact h.2
  unfold remainder at h₁
  linarith only [h₁]

variable (d : R3 → ℂ)

theorem re_weight : (fun x => (weight d x).re) = realArray d := by
  ext x
  simp only [weight,realArray,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem im_weight : (fun x => (weight d x).im) = imagArray d := by
  ext x
  simp only [weight,imagArray,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]

theorem mass_limit :
    Tendsto (mass S (weight d)) atTop (𝓝 (kernelGram S d)) := by
  rw [gram_arrays]
  have ht := ((gram_sum S (realArray d)).add (gram_sum S (imagArray d))).tendsto_sum_nat
  unfold mass
  rw [re_weight,im_weight]
  exact ht.comp (tendsto_add_atTop_nat 1)

theorem second_limit :
    Tendsto (fun n => Lens.constant * second S (weight d) n) atTop
      (𝓝 (kernelSecond S d)) := by
  rw [second_arrays]
  have ht := ((second_sum S (realArray d)).add (second_sum S (imagArray d))).tendsto_sum_nat
  unfold second
  rw [re_weight,im_weight]
  exact (ht.comp (tendsto_add_atTop_nat 1)).const_mul Lens.constant

theorem cubic_limit :
    Tendsto (fun n => Lens.constant * cubic S (weight d) n) atTop
      (𝓝 (kernelThird S d)) := by
  have ht := (Cubic.component_sum S d).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simp only [cubic,mul_sum]
  simpa only [Function.comp_def,Cubic.component,mul_sum] using ht

end Strichartz.Free.Gauss.PolynomialTest
