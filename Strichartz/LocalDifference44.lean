module

public import Strichartz.ResolventKraw32
import all Strichartz.ResolventKraw32
public import Strichartz.OuterKraw
import all Strichartz.OuterKraw

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A local certificate for a diagonal form on the Krawtchouk subspace.
The certificate uses the Gram matrix of residuals of a sparse operator.
No inverse of a dense Krawtchouk matrix occurs in the hypotheses. -/
noncomputable section
namespace Strichartz.Local44
open Finset
variable {I E : Type*} [Fintype I] [Fintype E]

theorem gram_duality (p d : I → ℝ) (H : E → I → ℝ) (C : E → ℝ)
    (M : ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i) (hM : M ≠ 0)
    (hgram : ∀ z : E → ℝ,
      (∑ i, (p i / d i) * (∑ e, z e * H e i)^2) ≤
        M^2 * ∑ e, C e * (z e)^2)
    (u : I → ℝ) (v : E → ℝ)
    (hpair : ∀ e, (∑ i, p i * H e i * u i) = M * C e * v e) :
    (∑ e, C e * (v e)^2) ≤ ∑ i, p i * d i * (u i)^2 := by
  let z : E → ℝ := fun e => v e / M
  let w : I → ℝ := fun i => ∑ e, z e * H e i
  have hn : 0 ≤ ∑ i, (p i / d i) * (d i * u i - w i)^2 :=
    sum_nonneg fun i _ => mul_nonneg (div_nonneg (hp i) (hd i).le) (sq_nonneg _)
  have hc : (∑ i, p i * u i * w i) = ∑ e, C e * (v e)^2 := by
    simp only [w, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    calc
      _ = z e * ∑ i, p i * H e i * u i := by
        rw [mul_sum]
        apply sum_congr rfl
        intros; ring
      _ = C e * (v e)^2 := by rw [hpair]; dsimp [z]; field_simp
  have he : (∑ i, (p i / d i) * (d i * u i - w i)^2) =
      (∑ i, p i * d i * (u i)^2) - 2 * (∑ e, C e * (v e)^2) +
        ∑ i, (p i / d i) * (w i)^2 := by
    rw [← hc, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    field_simp [(hd i).ne']
    <;> ring
  have hg := hgram z
  have hz : M^2 * (∑ e, C e * (z e)^2) = ∑ e, C e * (v e)^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    dsimp [z]
    field_simp
    <;> ring
  rw [hz] at hg
  change (∑ i, (p i / d i) * (w i)^2) ≤ _ at hg
  linarith only [hn, he, hg]

theorem local_form (p c d : I → ℝ) (H : E → I → ℝ) (C : E → ℝ)
    (M : ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i) (hM : M ≠ 0)
    (hgram : ∀ z : E → ℝ,
      (∑ i, (p i / d i) * (∑ e, z e * H e i)^2) ≤
        M^2 * ∑ e, C e * (z e)^2)
    (u : I → ℝ) (v : E → ℝ)
    (hpair : ∀ e, (∑ i, p i * H e i * u i) = M * C e * v e)
    (hsplit : (∑ i, p i * (d i - c i) * (u i)^2) = ∑ e, C e * (v e)^2) :
    0 ≤ ∑ i, p i * c i * (u i)^2 := by
  have h := gram_duality p d H C M hp hd hM hgram u v hpair
  rw [← hsplit] at h
  have he : (∑ i, p i * (d i - c i) * (u i)^2) =
      (∑ i, p i * d i * (u i)^2) - ∑ i, p i * c i * (u i)^2 := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intros; ring
  rw [he] at h
  linarith only [h]

#print axioms gram_duality
#print axioms local_form
end Strichartz.Local44
