module

public import Strichartz.FourBlockLowPowers
import all Strichartz.FourBlockLowPowers

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Sharp constants of the two small total degrees in the four-coordinate
estimate. A plane of degree three or four without individual indices one
or two is supported on the two Cartesian pure powers. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset

def lowRate (n : ℕ) : ℝ := if n = 3 then 3/8 else 13/32

theorem charged_bound {n : ℕ} (hn : 3 ≤ n) (hl : n ≤ 4) (H : ℕ → ℂ) (x y : ℂ)
    (h : ∀ b ∈ range (n+1), H b = amp n b x y) :
    lowRate n * pureRot n H ≤ charged n H := by
  have he : charged n H = charged n (fun b => amp n b x y) :=
    sum_congr rfl fun b hb => by rw [h b hb]
  rw [he,pureRot_amp (by omega) H x y h]
  rcases (show n=3 ∨ n=4 by omega) with rfl|rfl
  · rw [charged_three,lowRate,if_pos rfl]
  · rw [charged_four,lowRate,if_neg (by decide : (4:ℕ) ≠ 3)]
    exact le_add_of_nonneg_right (by positivity)

theorem low_gram_sharp (n : ℕ) (hn : 3 ≤ n) (hl : n ≤ 4)
    (F : ℕ → Index → ℂ) (x y z w : ℂ)
    (hz : ∀ b ∈ range (n+1),∀ i ∈ box (n-b) b, i ≠ (0,0) → i ≠ (n-b,b) → F b i = 0)
    (h₀ : ∀ b ∈ range (n+1), F b (0,0) = amp n b x y)
    (h₁ : ∀ b ∈ range (n+1), F b (n-b,b) = amp n b z w) :
    lowRate n * (pureRot n (fun b => F b (0,0)) + pureRot n (fun b => F b (n-b,b))) ≤
      ∑ b ∈ range (n+1), ((∑ i ∈ box (n-b) b, ‖F b i‖^2) - projected (n-b) b (F b)) := by
  rw [mul_add]
  refine (add_le_add (charged_bound hn hl _ x y h₀) (charged_bound hn hl _ z w h₁)).trans ?_
  rw [charged,charged,← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  have he := Nat.sub_add_cancel (mem_range_succ_iff.mp hb)
  rw [endpoint_defect (by omega) (F b) (hz b hb),he,← mul_add]
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (p_nn n b) (by norm_num)) (sq_nonneg _))

theorem low_gram_defect (n : ℕ) (hn : 3 ≤ n) (hl : n ≤ 4)
    (F : ℕ → Index → ℂ) (x y z w : ℂ)
    (hz : ∀ b ∈ range (n+1),∀ i ∈ box (n-b) b, i ≠ (0,0) → i ≠ (n-b,b) → F b i = 0)
    (h₀ : ∀ b ∈ range (n+1), F b (0,0) = amp n b x y)
    (h₁ : ∀ b ∈ range (n+1), F b (n-b,b) = amp n b z w) :
    3/8 * (pureRot n (fun b => F b (0,0)) + pureRot n (fun b => F b (n-b,b))) ≤
      ∑ b ∈ range (n+1), ((∑ i ∈ box (n-b) b, ‖F b i‖^2) - projected (n-b) b (F b)) := by
  refine le_trans ?_ (low_gram_sharp n hn hl F x y z w hz h₀ h₁)
  exact mul_le_mul_of_nonneg_right (by unfold lowRate; split <;> norm_num)
    (by unfold pureRot; positivity)

end Strichartz.Free.Stability.Hermite.Four
