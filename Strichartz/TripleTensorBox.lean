module

public import Strichartz.TripleTensorDefs
import all Strichartz.TripleTensorDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The weight d has three axis terms and three plane terms.
On a tensor cube all six give products of one-dimensional sums. -/
open Finset
namespace Strichartz.TripleBlock
noncomputable section

def charge (f : ℕ → ℂ) (a b c : ℕ) : ℝ :=
  (d a b c : ℝ) * ↑(a.factorial * b.factorial * c.factorial) *
    ‖f a * f b * f c‖^2

theorem charge_nonneg (f : ℕ → ℂ) (a b c : ℕ) : 0 ≤ charge f a b c := by
  have hd : 0 ≤ (d a b c : ℝ) := by exact_mod_cast (d_bounds a b c).1
  unfold charge
  positivity

private def component (f : ℕ → ℂ) (i : ℕ) := (i.factorial:ℝ)*‖f i‖^2
private def ground (f : ℕ → ℂ) (i : ℕ) := if i = 0 then component f i else 0
private def primary (f : ℕ → ℂ) (i : ℕ) := if i = 0 then 0 else (x i:ℝ)*component f i
private def secondary (f : ℕ → ℂ) (i : ℕ) :=
  if i = 0 then 0 else (2/5-(x i:ℝ))*component f i

private theorem charge_eq (f : ℕ → ℂ) (a b c : ℕ) : charge f a b c =
    primary f a * ground f b * ground f c + ground f a * primary f b * ground f c +
    ground f a * ground f b * primary f c + (33/2) * (
      ground f a * secondary f b * secondary f c +
      secondary f a * ground f b * secondary f c +
      secondary f a * secondary f b * ground f c) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp only [charge,primary,ground,secondary,component,d,pair,ha,hb,hc,if_true,if_false,
      norm_mul,mul_pow] <;> push_cast <;> ring

private theorem ground_sum (N : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range (N+1), ground f i = ‖f 0‖^2 := by
  simp [ground,component]

private theorem primary_sum (N : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range (N+1), primary f i = 2/5 * tailU N f - tailZ N f := by
  rw [sum_range_succ',tailU,tailZ,mul_sum,← sum_sub_distrib]
  simp only [primary,component,Nat.succ_ne_zero,if_false,if_true,add_zero]
  exact sum_congr rfl fun i _ => by ring

private theorem secondary_sum (N : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range (N+1), secondary f i = tailZ N f := by
  rw [sum_range_succ']
  simp [secondary,component,tailZ]

theorem charge_box (N : ℕ) (f : ℕ → ℂ) :
    (∑ a ∈ range (N+1), ∑ b ∈ range (N+1), ∑ c ∈ range (N+1), charge f a b c) =
      3*(‖f 0‖^2)^2*(2/5*tailU N f-tailZ N f) + 99/2*‖f 0‖^2*(tailZ N f)^2 := by
  simp only [charge_eq,← mul_sum,← sum_mul,sum_add_distrib]
  simp only [ground_sum,primary_sum,secondary_sum]
  ring

end
end Strichartz.TripleBlock
