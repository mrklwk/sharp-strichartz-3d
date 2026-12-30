module

public import Strichartz.CostPay
import all Strichartz.CostPay

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open Real
namespace Strichartz.Cost

def Bid.term (p : ℕ → ℝ) (t : Bid) :=
  √((t.n:ℝ)/t.d * (val p (ids t.a) * val p (ids t.b) * val p (ids t.c)))

def Tail.term (p : ℕ → ℝ) (t : Tail) :=
  √(47/50 * (cost p t.g * val p (ids t.c)))

theorem triple {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (t : Bid)
    (ht : t.good = true) :
    172/1000*(Q:ℝ)*√((t.n:ℝ)/t.d * (a*b*c)) ≤
    t.f.u*b*c+(t.g.u*a*c+t.h.u*a*b)+(t.f.v*a+t.g.v*b+t.h.v*c) := by
  simp only [Bid.good,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hf,hg⟩,hh⟩,he⟩ := ht
  have h₁ := Fee.pay hf (mul_nonneg hb hc) ha
  have h₂ := Fee.pay hg (mul_nonneg ha hc) hb
  have h₃ := Fee.pay hh (mul_nonneg ha hb) hc
  have h₄ := root he (mul_nonneg (mul_nonneg ha hb) hc)
  rw [show b*c*a = a*b*c by ring] at h₁
  rw [show a*c*b = a*b*c by ring] at h₂
  push_cast at h₄
  apply le_of_mul_le_mul_left _ qpos
  linarith only [h₁,h₂,h₃,h₄]

variable (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
include hp

theorem Bid.bound (t : Bid) (ht : t.good = true) :
    172/1000*(Q:ℝ)*term p t ≤ cost p t.pairs + val p t.lin := by
  simp only [pairs,lin,cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    val_append,val_scale]
  exact triple (val_nn p hp _) (val_nn p hp _) (val_nn p hp _) t ht

theorem Tail.bound (t : Tail) (ht : t.good = true) :
    172/1000*(Q:ℝ)*term p t ≤ cost p t.pairs + val p t.lin := by
  obtain ⟨hf,he⟩ := Bool.and_eq_true_iff.mp ht
  have hc := val_nn p hp (ids t.c)
  have hg := cost_nn p hp t.g
  have h₁ := Fee.pay hf hg hc
  have h₂ := root he (mul_nonneg hg hc)
  norm_num only [Nat.cast_ofNat] at h₂
  rw [pairs,lin,cost_stretch,val_scale,term]
  apply le_of_mul_le_mul_left _ qpos
  linarith only [h₁,h₂]

end Strichartz.Cost
