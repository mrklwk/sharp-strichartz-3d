module

public import Strichartz.ZonalCatalog
import all Strichartz.ZonalCatalog

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Homogeneity and monotonicity of the finite cubic majorant. -/
noncomputable section
open Finset Real
namespace Strichartz.Cost

theorem val_dom {p q : ℕ → ℝ} {m : ℝ} (h : ∀ i, p i ≤ m*q i) (s : Bag) :
    val p s ≤ m * val q s := by
  induction s with
  | nil => simp [val,read]
  | cons a s ih =>
    rw [show a :: s = [a] ++ s by rfl,val_append,val_append,mul_add]
    apply add_le_add _ ih
    simp only [val,read,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [mul_left_comm m]
    exact mul_le_mul_of_nonneg_left (h _) (by positivity)

theorem term_dom {p q : ℕ → ℝ} {m : ℝ} (hm : 0 ≤ m) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, p i ≤ m*q i) (t : Bid) :
    Bid.term p t ≤ √m*m * Bid.term q t := by
  have h₁ := val_dom h (ids t.a)
  have h₂ := val_dom h (ids t.b)
  have h₃ := val_dom h (ids t.c)
  have hb := val_nn p hp (ids t.b)
  have hc := val_nn p hp (ids t.c)
  have ha := (val_nn p hp _).trans h₁
  have hh := mul_le_mul (mul_le_mul h₁ h₂ hb ha) h₃ hc (mul_nonneg ha (hb.trans h₂))
  unfold Bid.term
  have he : √m*m = √(m*m^2) := by rw [sqrt_mul hm,sqrt_sq hm]
  rw [he,← sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (t.n:ℝ)/t.d)).trans_eq (by ring)

theorem sum_dom {p q : ℕ → ℝ} {m : ℝ} (hm : 0 ≤ m) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, p i ≤ m*q i) (s : List Bid) :
    (s.map (Bid.term p)).sum ≤ √m*m * (s.map (Bid.term q)).sum := by
  induction s with
  | nil => simp
  | cons t s ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (term_dom hm hp h t) ih

end Strichartz.Cost
